using System;
using System.Linq;
using System.Collections.Generic;

// All parastrophes, with independent pivots. Compile with TradeFrontier and
// Orbit.
public sealed partial class TradeFrontier {
  public static List<byte[]> Pivots(byte[] q, int support) {
    if (q.Length != 100 || q.Any(i => i >= 10) || support < 0 || support > 3)
      throw new ArgumentException("pivot shape or support");
    OrbitPool(q, 0);
    var inv = new int[10];
    for (int i = 0; i < 10; i++)
      inv[q[10 * i]] = i;
    var pool = new List<byte[]>();
    var seen = new HashSet<string>();
    foreach (var axes in new[] { "012", "021", "102", "120", "201", "210" }) {
      var a = new int[100];
      for (int i = 0; i < 100; i++) {
        int[] t = { i / 10, i % 10, q[i] };
        a[10 * t[axes[0] - '0'] + t[axes[1] - '0']] = t[axes[2] - '0'];
      }
      for (int corner = 0; corner < 100; corner++) {
        var z = a[corner];
        int swap(int v) => v == z ? 0 : v == 0 ? z : v;
        var g = new byte[100];
        for (int i = 0; i < 100; i++) {
          int r = inv[swap(a[i / 10 * 10 + corner % 10])],
              c = swap(a[corner / 10 * 10 + i % 10]);
          g[10 * r + c] = (byte)swap(a[i]);
        }
        foreach (var h in OrbitPool(g, support)) {
          if (seen.Add(Convert.ToBase64String(h)))
            pool.Add(h);
        }
      }
    }
    if (!pool.First().SequenceEqual(q))
      throw new Exception("missing anchor");
    return pool;
  }
  public void Pivot(byte[] seed, int[] support, int round, bool balanced) {
    if (seed.Length != 300 || support.Length != 3)
      throw new ArgumentException("triple required");
    var l = Enumerable.Range(0, 3)
                .Select(i => Pivots(seed.Skip(i * 100).Take(100).ToArray(),
                                    support[i]))
                .ToArray();
    if ((long)(l[0].Count + l[1].Count) * l[2].Count > 1250000000)
      throw new ArgumentException("pair memory");
    Explore(l, 110000, round, balanced);
  }
}
