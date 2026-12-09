// Colored sum C1+C2+C3 in F_p^3 for random polynomial curves
// gamma_i(t)=(f_i1,f_i2,f_i3), deg<=D, f(0)=0. Output: per trial coverage
// fraction and max multiplicity. Summary: histogram of coverage.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned long long s = 88172645463325252ULL;
static unsigned long long xr() {
  s ^= s << 13;
  s ^= s >> 7;
  s ^= s << 17;
  return s;
}
int main(int argc, char **argv) {
  if (argc < 4 || argc > 5 || atoi(argv[1]) < 2 || atoi(argv[1]) > 64 ||
      atoi(argv[2]) < 1 || atoi(argv[2]) > 7 || atoi(argv[3]) < 1)
    return 2;
  int p = atoi(argv[1]), D = atoi(argv[2]), T = atoi(argv[3]);
  if (argc > 4)
    s += atoi(argv[4]);
  int P3 = p * p * p;
  int *cnt = malloc(sizeof(int) * P3);
  int pts[3][64][3];
  double best = 0;
  int hist[21] = {0};
  for (int tr = 0; tr < T; tr++) {
    for (int i = 0; i < 3; i++) {
      int c[3][8];
      for (int k = 0; k < 3; k++)
        for (int e = 1; e <= D; e++)
          c[k][e] = xr() % p;
      for (int t = 0; t < p; t++)
        for (int k = 0; k < 3; k++) {
          long v = 0, pw = 1;
          for (int e = 1; e <= D; e++) {
            pw = pw * t % p;
            v = (v + c[k][e] * pw) % p;
          }
          pts[i][t][k] = v;
        }
    }
    memset(cnt, 0, sizeof(int) * P3);
    for (int a = 0; a < p; a++)
      for (int b = 0; b < p; b++) {
        int x = (pts[0][a][0] + pts[1][b][0]) % p,
            y = (pts[0][a][1] + pts[1][b][1]) % p,
            z = (pts[0][a][2] + pts[1][b][2]) % p;
        for (int c = 0; c < p; c++) {
          int X = (x + pts[2][c][0]) % p, Y = (y + pts[2][c][1]) % p,
              Z = (z + pts[2][c][2]) % p;
          cnt[(X * p + Y) * p + Z]++;
        }
      }
    int cov = 0, mx = 0;
    for (int i = 0; i < P3; i++) {
      if (cnt[i])
        cov++;
      if (cnt[i] > mx)
        mx = cnt[i];
    }
    double f = (double)cov / P3;
    hist[(int)(f * 20)]++;
    if (f > best) {
      best = f;
    }
    if (f > 0.9)
      printf("HIGH tr=%d cov=%.4f max=%d\n", tr, f, mx);
  }
  printf("p=%d D=%d T=%d best=%.4f hist(0.05 bins):", p, D, T, best);
  for (int i = 0; i < 21; i++)
    printf(" %d", hist[i]);
  printf("\n");
}
