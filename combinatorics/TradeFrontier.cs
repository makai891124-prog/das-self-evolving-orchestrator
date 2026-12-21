using System;
using System.Linq;
using System.Numerics;
using System.IO;
using System.Collections.Generic;
// Finite Hamming balls in three order-ten Latin squares. Borders stay fixed.
// Set balanced to prioritize the weakest pair before total pair coverage.
public sealed partial class TradeFrontier {
  readonly string dir;
  public TradeFrontier(string path) { dir = path; }
  static int Cover(byte[] a, byte[] b) {
    Span<ulong> bits = stackalloc ulong[2];
    bits.Clear();
    for (int p = 0; p < 100; p++) {
      int z = 10 * a[p] + b[p];
      bits[z >> 6] |= 1UL << z;
    }
    return BitOperations.PopCount(bits[0]) + BitOperations.PopCount(bits[1]);
  }
  static int pc(int x) { return BitOperations.PopCount((uint)x); }
  struct Plan {
    public byte[] row;
    public int cost;
    public ulong lo, hi;
  }
  static void rows(byte[] q, int r, int source, int set, int col, int bound,
                   Plan cur, int occupied, List<Plan> list) {
    if (col == 10) {
      if (cur.cost >= 2) {
        cur.row = (byte[])cur.row.Clone();
        list.Add(cur);
      }
      return;
    }
    while (set != 0) {
      int bit = set & -set;
      set -= bit;
      int other = BitOperations.TrailingZeroCount((uint)bit);
      if (col == 0 && other != r)
        continue;
      int u = q[10 * other + col];
      if ((occupied & (1 << u)) != 0)
        continue;
      Plan next = cur;
      if (r != other && ++next.cost > bound)
        continue;
      next.row[col] = (byte)u;
      int pos = u * 10 + col;
      if (pos < 64)
        next.lo |= 1UL << pos;
      else
        next.hi |= 1UL << (pos - 64);
      rows(q, r, source, source, col + 1, bound, next, occupied | (1 << u),
           list);
    }
  }
  static void pack(byte[] v, int[] id, List<Plan>[] opts, int depth, int remain,
                   ulong lo, ulong hi, List<byte[]> found) {
    if (depth == id.Length) {
      found.Add((byte[])v.Clone());
      return;
    }
    int maximum = remain - 2 * (id.Length - 1 - depth);
    foreach (var z in opts[depth]) {
      if (z.cost > maximum)
        break;
      if (((z.lo & lo) | (z.hi & hi)) != 0)
        continue;
      Array.Copy(z.row, 0, v, id[depth] * 10, 10);
      pack(v, id, opts, depth + 1, remain - z.cost, lo | z.lo, hi | z.hi,
           found);
    }
  }
  static List<byte[]> Group(byte[] q, int k, int maxdiff) {
    var result = new List<byte[]>() { q };
    for (int set = 2; set < 1024; set += 2) {
      if (pc(set) < 2 || pc(set) > k || pc(set) * 2 > maxdiff)
        continue;
      int[] id =
          Enumerable.Range(1, 9).Where(x => (set & (1 << x)) != 0).ToArray();
      var opts = new List<Plan>[id.Length];
      for (int i = 0; i < id.Length; i++) {
        var ps = new List<Plan>();
        rows(q, id[i], set, set, 0, maxdiff - 2 * (id.Length - 1),
             new Plan { row = new byte[10] }, 0, ps);
        opts[i] = ps.OrderBy(x => x.cost).ToList();
      }
      pack((byte[])q.Clone(), id, opts, 0, maxdiff, 0, 0, result);
    }
    foreach (var v in result) {
      if (Enumerable.Range(0, 10).Any(x => Enumerable.Range(0, 10)
                                                   .Select(y => v[10 * x + y])
                                                   .Distinct()
                                                   .Count() != 10 ||
                                           Enumerable.Range(0, 10)
                                                   .Select(y => v[10 * y + x])
                                                   .Distinct()
                                                   .Count() != 10 ||
                                           v[10 * x] != q[10 * x] ||
                                           v[x] != q[x]))
        throw new Exception("shape drift");
    }
    return result;
  }
  static byte[][] Pair(List<byte[]> a, List<byte[]> b) {
    var r = new byte[a.Count][];
    System.Threading.Tasks.Parallel.For(
        0, a.Count,
        new System.Threading.Tasks.ParallelOptions { MaxDegreeOfParallelism =
                                                         4 },
        i => {
          var row = new byte[b.Count];
          r[i] = row;
          for (int j = 0; j < b.Count; j++)
            row[j] = (byte)Cover(a[i], b[j]);
        });
    return r;
  }
  static int objective(int a, int b, int c, bool balanced) {
    return a + b + c + (balanced ? 1000 * Math.Min(a, Math.Min(b, c)) : 0);
  }
  public void Run(byte[] seed, int[] radii, int cap, int round, bool balanced) {
    if (seed.Length != 300 || seed.Any(e => e >= 10) || radii.Length != 3 ||
        radii.Any(e => e < 0 || e > 16) || cap < 1)
      throw new ArgumentException(
          "order ten and one radius per square required");
    var l = Enumerable.Range(0, 3)
                .Select(s => Group(seed.Skip(100 * s).Take(100).ToArray(),
                                   radii[s] / 2, radii[s]))
                .ToArray();
    Explore(l, cap, round, balanced);
  }
  void Explore(List<byte[]>[] l, int cap, int round, bool balanced) {
    var start = Enumerable.Range(0, 3)
                    .Select(s => Cover(l[s][0], l[(s + 1) % 3][0]))
                    .ToArray();
    int score = objective(start[0], start[1], start[2], balanced);
    Console.WriteLine("groups " + String.Join(",", l.Select(r => r.Count)));
    if (l.Any(r => r.Count > cap))
      throw new Exception("memory cap");
    var ac = Pair(l[0], l[2]);
    var bc = Pair(l[1], l[2]);
    var cm = bc.Select(r => (int)r.Max()).ToArray();
    int best = score, equals = 0;
    long tested = 0;
    for (int i = 0; i < l[0].Count; i++) {
      int ma = ac[i].Max();
      int[] index = null;
      for (int j = 0; j < l[1].Count; j++) {
        int baseScore = Cover(l[0][i], l[1][j]);
        if (objective(baseScore, ma, cm[j], balanced) < best)
          continue;
        if (index == null)
          index = Enumerable.Range(0, ac[i].Length)
                      .OrderByDescending(k => ac[i][k])
                      .ToArray();
        foreach (int k in index) {
          if (objective(baseScore, ac[i][k], cm[j], balanced) < best)
            break;
          tested++;
          int total = objective(baseScore, ac[i][k], bc[j][k], balanced);
          if (total < best)
            continue;
          byte[] v = l[0][i].Concat(l[1][j]).Concat(l[2][k]).ToArray();
          if (total > best) {
            best = total;
            equals = 0;
            File.WriteAllText(
                Path.Combine(dir, "witness" + round + "-" + total + ".csv"),
                String.Join(",", v));
          }
          if (equals < 100)
            File.WriteAllText(Path.Combine(dir, "match" + round + "-" + best +
                                                    "-" + equals + ".csv"),
                              String.Join(",", v));
          equals++;
        }
      }
    }
    var line = String.Join(",", round, score, l[0].Count, l[1].Count,
                           l[2].Count, best, equals, tested);
    File.AppendAllText(Path.Combine(dir, "frontier.log"), line + "\n");
    Console.WriteLine(line);
  }
}
