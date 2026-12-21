using System;
using System.Linq;
using System.Collections.Generic;

public static class CommonLines {
  // Disjoint values in all four columns of the orthogonal array.
  public static int[] Profile(string a, string b) {
    var counts = new int[11];
    void Visit(int r, int cols, int x, int y) {
      counts[r]++;
      if (r == 10)
        return;
      for (int j = 0; j < 10; j++) {
        int q = 1 << j;
        if ((cols & q) != 0)
          continue;
        int l = 1 << (a[10 * r + j] - '0'), m = 1 << (b[10 * r + j] - '0');
        if ((l & x) == 0 && (m & y) == 0)
          Visit(r + 1, cols | q, x | l, y | m);
      }
    }
    Visit(0, 0, 0, 0);
    return counts;
  }
}
