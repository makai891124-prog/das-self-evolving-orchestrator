using System;
using System.Linq;
using System.Collections.Generic;

// Compile together with TradeFrontier.cs. Grid zero is the large orbit.
// The row, column and symbol permutations are linked by the given borders.
public sealed partial class TradeFrontier {
  static List<byte[]> OrbitPool(byte[] q, int moves, bool transpose = false) {
    int[] inv = new int[10], p = new int[10];
    for (int i = 0; i < 10; i++) {
      inv[q[10 * i]] = i;
      if (q[i] != i ||
          Enumerable.Range(0, 10)
                  .Select(j => q[i * 10 + j])
                  .Distinct()
                  .Count() != 10 ||
          Enumerable.Range(0, 10)
                  .Select(j => q[j * 10 + i])
                  .Distinct()
                  .Count() != 10)
        throw new ArgumentException("expected normalized Latin square");
    }
    var pool = new List<byte[]>();
    void Extend(int index, int unused, int free) {
      if (index == 10) {
        var v = new byte[100];
        for (int r = 0; r < 10; r++) {
          int mapped = inv[p[q[10 * r]]];
          for (int j = 0; j < 10; j++)
            v[10 * mapped + p[j]] = (byte)p[q[10 * r + j]];
        }
        pool.Add(v);
        if (transpose) {
          var w = new byte[100];
          for (int r = 0; r < 10; r++)
            for (int j = 0; j < 10; j++)
              w[10 * inv[p[j]] + p[q[10 * r]]] = (byte)p[q[10 * r + j]];
          pool.Add(w);
        }
        return;
      }
      for (int a = 1; a < 10; a++) {
        int bit = 1 << a;
        if ((unused & bit) == 0 || (free == 0 && a != index))
          continue;
        p[index] = a;
        Extend(index + 1, unused ^ bit, free - (a == index ? 0 : 1));
      }
    }
    Extend(1, 1022, moves);
    return pool;
  }
  public void Orbit(byte[] seed, int smallSupport, int round, bool balanced) {
    if (seed.Length != 300 || seed.Any(v => v > 9) || smallSupport < 0 ||
        smallSupport > 4)
      throw new ArgumentException(
          "order ten and secondary support at most four");
    var l = Enumerable.Range(0, 3)
                .Select(i => OrbitPool(seed.Skip(100 * i).Take(100).ToArray(),
                                       i == 0 ? 9 : smallSupport))
                .ToArray();
    Explore(l, 362880, round, balanced);
  }
  public void BothOrientations(byte[] seed, int round, bool balanced) {
    if (seed.Length != 300 || seed.Any(v => v > 9))
      throw new ArgumentException("order ten required");
    var l = Enumerable.Range(0, 3)
                .Select(i => OrbitPool(seed.Skip(100 * i).Take(100).ToArray(),
                                       i == 0 ? 6 : 4, true))
                .ToArray();
    Explore(l, 60000, round, balanced);
  }
}
