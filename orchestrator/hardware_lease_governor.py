"""Exclusive Hardware Lease & Thermal/Memory Circuit-Breaker Governor.

Aligned with `lean/OrchestratorGovernance.lean` (`vram_concurrency_matrix_exact`,
`runLeaseSchedule_preserves_safety`) for a single 16 GiB VRAM RTX 4070 Ti SUPER + 31.6 GiB RAM host.
"""

from __future__ import annotations

import contextlib
import ctypes
import os
import sqlite3
import subprocess
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, Iterator, Optional

SAFE_VRAM_CAP_MIB = 14800
SAFE_GPU_TEMP_C = 82
MIN_FREE_RAM_GIB = 3.5

TIER_VRAM_RESERVATION_MIB: Dict[str, int] = {
    "idle_cpu_audit": 0,
    "tier0_quatso4_350m": 1050,
    "tier1_qwen7b_nf4": 5600,
    "tier2_qwen4_35b_hyperstream": 13900,
    "sleep_orthogonal_consolidation": 13800,
}


@dataclass(frozen=True)
class HostTelemetry:
    total_ram_gib: float
    free_ram_gib: float
    gpu_name: str
    gpu_total_vram_mib: int
    gpu_used_vram_mib: int
    gpu_free_vram_mib: int
    gpu_temp_c: int
    gpu_available: bool


class _MEMORYSTATUSEX(ctypes.Structure):
    _fields_ = [
        ("dwLength", ctypes.c_ulong),
        ("dwMemoryLoad", ctypes.c_ulong),
        ("ullTotalPhys", ctypes.c_ulonglong),
        ("ullAvailPhys", ctypes.c_ulonglong),
        ("ullTotalPageFile", ctypes.c_ulonglong),
        ("ullAvailPageFile", ctypes.c_ulonglong),
        ("ullTotalVirtual", ctypes.c_ulonglong),
        ("ullAvailVirtual", ctypes.c_ulonglong),
        ("sullAvailExtendedVirtual", ctypes.c_ulonglong),
    ]


def probe_host_telemetry() -> HostTelemetry:
    """Query physical RAM and NVIDIA GPU VRAM/temperature without loading PyTorch CUDA contexts."""
    total_ram_gib = 32.0
    free_ram_gib = 16.0
    if os.name == "nt":
        try:
            stat = _MEMORYSTATUSEX()
            stat.dwLength = ctypes.sizeof(_MEMORYSTATUSEX)
            if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(stat)):
                total_ram_gib = round(stat.ullTotalPhys / (1024**3), 2)
                free_ram_gib = round(stat.ullAvailPhys / (1024**3), 2)
        except Exception:
            pass

    gpu_name = "cpu_only"
    total_vram = 0
    used_vram = 0
    free_vram = 0
    temp_c = 0
    gpu_ok = False
    try:
        proc = subprocess.run(
            [
                "nvidia-smi",
                "--query-gpu=name,memory.total,memory.used,memory.free,temperature.gpu",
                "--format=csv,noheader,nounits",
            ],
            capture_output=True,
            text=True,
            timeout=5,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            first = proc.stdout.strip().splitlines()[0]
            parts = [p.strip() for p in first.split(",")]
            if len(parts) >= 5:
                gpu_name = parts[0]
                total_vram = int(float(parts[1]))
                used_vram = int(float(parts[2]))
                free_vram = int(float(parts[3]))
                temp_c = int(float(parts[4]))
                gpu_ok = True
    except Exception:
        pass

    return HostTelemetry(
        total_ram_gib=total_ram_gib,
        free_ram_gib=free_ram_gib,
        gpu_name=gpu_name,
        gpu_total_vram_mib=total_vram,
        gpu_used_vram_mib=used_vram,
        gpu_free_vram_mib=free_vram,
        gpu_temp_c=temp_c,
        gpu_available=gpu_ok,
    )


class HardwareLeaseGovernor:
    """WAL SQLite exclusive GPU/RAM lease table preventing concurrent 35B/7B/training OOM."""

    def __init__(
        self,
        db_path: Path,
        safe_vram_cap_mib: int = SAFE_VRAM_CAP_MIB,
        safe_gpu_temp_c: int = SAFE_GPU_TEMP_C,
        min_free_ram_gib: float = MIN_FREE_RAM_GIB,
    ) -> None:
        self.db_path = db_path
        self.safe_vram_cap_mib = safe_vram_cap_mib
        self.safe_gpu_temp_c = safe_gpu_temp_c
        self.min_free_ram_gib = min_free_ram_gib
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self._init_db()

    @contextlib.contextmanager
    def _connect(self) -> Iterator[sqlite3.Connection]:
        conn = sqlite3.connect(str(self.db_path), timeout=15.0, isolation_level=None)
        conn.execute("PRAGMA journal_mode=WAL;")
        conn.execute("PRAGMA synchronous=NORMAL;")
        try:
            yield conn
        finally:
            conn.close()

    def _init_db(self) -> None:
        with self._connect() as conn:
            conn.execute("BEGIN IMMEDIATE;")
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS hardware_leases (
                    holder_id TEXT PRIMARY KEY,
                    tier TEXT NOT NULL,
                    reserved_vram_mib INTEGER NOT NULL,
                    acquired_at REAL NOT NULL,
                    expires_at REAL NOT NULL
                )
                """
            )
            conn.execute("COMMIT;")

    def check_circuit_breakers(self, telemetry: Optional[HostTelemetry] = None) -> tuple[bool, str, HostTelemetry]:
        tel = telemetry or probe_host_telemetry()
        if tel.free_ram_gib < self.min_free_ram_gib:
            return False, f"CIRCUIT_BREAKER_LOW_RAM:{tel.free_ram_gib:.2f}GiB<{self.min_free_ram_gib:.2f}GiB", tel
        if tel.gpu_available:
            if tel.gpu_temp_c > self.safe_gpu_temp_c:
                return False, f"CIRCUIT_BREAKER_GPU_OVERHEAT:{tel.gpu_temp_c}C>{self.safe_gpu_temp_c}C", tel
            if tel.gpu_used_vram_mib > self.safe_vram_cap_mib:
                return False, f"CIRCUIT_BREAKER_VRAM_CAP:{tel.gpu_used_vram_mib}MiB>{self.safe_vram_cap_mib}MiB", tel
        return True, "OK", tel

    def can_coexist(self, tier_a: str, tier_b: str) -> bool:
        va = TIER_VRAM_RESERVATION_MIB[tier_a]
        vb = TIER_VRAM_RESERVATION_MIB[tier_b]
        return (va + vb) <= self.safe_vram_cap_mib

    def acquire_lease(
        self,
        holder_id: str,
        tier: str,
        ttl_seconds: float = 1800.0,
        telemetry: Optional[HostTelemetry] = None,
    ) -> tuple[bool, str]:
        if tier not in TIER_VRAM_RESERVATION_MIB:
            raise ValueError(f"Unknown workload tier: {tier}")
        req_vram = TIER_VRAM_RESERVATION_MIB[tier]
        if req_vram > self.safe_vram_cap_mib:
            return False, f"REJECTED_TIER_EXCEEDS_CAP:{req_vram}>{self.safe_vram_cap_mib}"

        ok_cb, cb_reason, tel = self.check_circuit_breakers(telemetry)
        if not ok_cb and tier != "idle_cpu_audit":
            return False, cb_reason

        now = time.time()
        with self._connect() as conn:
            conn.execute("BEGIN IMMEDIATE;")
            try:
                conn.execute("DELETE FROM hardware_leases WHERE expires_at <= ?", (now,))
                other_rows = conn.execute(
                    "SELECT holder_id, tier, reserved_vram_mib FROM hardware_leases WHERE holder_id != ?",
                    (holder_id,),
                ).fetchall()
                other_vram = sum(int(r[2]) for r in other_rows)
                if (other_vram + req_vram) > self.safe_vram_cap_mib:
                    active_desc = "+".join(f"{r[1]}({r[2]}MiB)" for r in other_rows) or "none"
                    conn.execute("ROLLBACK;")
                    return (
                        False,
                        f"LEASE_BUSY_MUTUAL_EXCLUSION:active={active_desc}[sum={other_vram}MiB]+req={tier}({req_vram}MiB)>{self.safe_vram_cap_mib}MiB",
                    )
                conn.execute(
                    """
                    INSERT INTO hardware_leases (holder_id, tier, reserved_vram_mib, acquired_at, expires_at)
                    VALUES (?, ?, ?, ?, ?)
                    ON CONFLICT(holder_id) DO UPDATE SET
                        tier=excluded.tier,
                        reserved_vram_mib=excluded.reserved_vram_mib,
                        acquired_at=excluded.acquired_at,
                        expires_at=excluded.expires_at
                    """,
                    (holder_id, tier, req_vram, now, now + ttl_seconds),
                )
                conn.execute("COMMIT;")
            except Exception:
                conn.execute("ROLLBACK;")
                raise
        return True, f"LEASE_GRANTED:{tier}:{req_vram}MiB"

    def release_lease(self, holder_id: str) -> None:
        with self._connect() as conn:
            conn.execute("BEGIN IMMEDIATE;")
            conn.execute("DELETE FROM hardware_leases WHERE holder_id = ?", (holder_id,))
            conn.execute("COMMIT;")

    def current_status(self) -> Dict[str, Any]:
        ok_cb, reason, tel = self.check_circuit_breakers()
        now = time.time()
        active_leases = []
        with self._connect() as conn:
            rows = conn.execute(
                "SELECT holder_id, tier, reserved_vram_mib, expires_at FROM hardware_leases WHERE expires_at > ? ORDER BY acquired_at",
                (now,),
            ).fetchall()
            for r in rows:
                active_leases.append(
                    {
                        "holder_id": r[0],
                        "tier": r[1],
                        "reserved_vram_mib": int(r[2]),
                        "remaining_seconds": round(float(r[3]) - now, 1),
                    }
                )
        return {
            "circuit_breaker_ok": ok_cb,
            "circuit_breaker_reason": reason,
            "total_reserved_vram_mib": sum(x["reserved_vram_mib"] for x in active_leases),
            "active_leases": active_leases,
            "telemetry": asdict(tel),
        }
