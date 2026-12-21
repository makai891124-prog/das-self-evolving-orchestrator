using System;
using System.Collections.Generic;
using System.Numerics;
using System.Linq;

// Independent column-first transversal generation and dancing-links
// enumeration.
public sealed class MateCheck {
  readonly int n;
  readonly string q;
  readonly int[] line;
  readonly List<int[]> all = new();
  int[] L, R, U, D, C, S, Row;
  readonly List<string> result = new();
  readonly char[] m;
  void Generate(int c, int free, int used) {
    if (c < 0) {
      all.Add((int[])line.Clone());
      return;
    }
    for (int r = n - 1; r >= 0; r--) {
      if ((free & (1 << r)) == 0)
        continue;
      int pos = n * r + c;
      int symbol = 1 << (q[pos] - '0');
      if ((symbol & used) != 0)
        continue;
      line[c] = pos;
      Generate(c - 1, free ^ (1 << r), used | symbol);
    }
  }
  void Remove(int c) {
    R[L[c]] = R[c];
    L[R[c]] = L[c];
    for (int i = D[c]; i != c; i = D[i])
      for (int j = R[i]; j != i; j = R[j]) {
        D[U[j]] = D[j];
        U[D[j]] = U[j];
        S[C[j]]--;
      }
  }
  void Restore(int c) {
    for (int i = U[c]; i != c; i = U[i])
      for (int j = L[i]; j != i; j = L[j]) {
        D[U[j]] = j;
        U[D[j]] = j;
        S[C[j]]++;
      }
    R[L[c]] = c;
    L[R[c]] = c;
  }
  void Solve() {
    if (L[0] == 0) {
      result.Add(new string(m));
      return;
    }
    int c = L[0];
    for (int j = L[c]; j != 0; j = L[j])
      if (S[j] < S[c])
        c = j;
    if (S[c] == 0)
      return;
    Remove(c);
    for (int i = D[c]; i != c; i = D[i]) {
      int[] a = all[Row[i]];
      char letter = (char)('0' + a.First(x => x < n));
      foreach (int x in a)
        m[x] = letter;
      for (int j = R[i]; j != i; j = R[j])
        Remove(C[j]);
      Solve();
      for (int j = L[i]; j != i; j = L[j])
        Restore(C[j]);
    }
    Restore(c);
  }
  public MateCheck(string input) {
    q = input;
    n = (int)Math.Sqrt(q.Length);
    if (n * n != q.Length || n < 2 || n > 10 ||
        q.Any(c => c < '0' || c >= '0' + n))
      throw new ArgumentException("Latin digits");
    for (int i = 0; i < n; i++) {
      if (q.Skip(i * n).Take(n).Distinct().Count() != n ||
          Enumerable.Range(0, n).Select(k => q[k * n + i]).Distinct().Count() !=
              n)
        throw new ArgumentException("Latin required");
    }
    m = new char[n * n];
    line = new int[n];
    Generate(n - 1, (1 << n) - 1, 0);
    int heads = n * n + 1, count = heads + all.Count * n;
    L = new int[count];
    R = new int[count];
    U = new int[count];
    D = new int[count];
    C = new int[count];
    S = new int[heads];
    Row = new int[count];
    for (int j = 0; j < heads; j++) {
      L[j] = (j + heads - 1) % heads;
      R[j] = (j + 1) % heads;
      D[j] = U[j] = j;
    }
    for (int i = 0; i < all.Count; i++) {
      int start = heads + n * i;
      for (int t = 0; t < n; t++) {
        int z = start + t;
        int c = 1 + all[i][t];
        S[c]++;
        C[z] = c;
        Row[z] = i;
        D[z] = c;
        U[z] = U[c];
        D[U[z]] = z;
        U[c] = z;
        R[z] = start + (t + 1) % n;
        L[z] = start + (t + n - 1) % n;
      }
    }
    Solve();
  }
  public int Lines => all.Count;
  public string[] Mates => result.ToArray();
}
