// For each unordered type (i<=j<=k) [or (i<=j) in 2D], compute covered set;
// report obs union-miss vs independence product prod(1-cov_T).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int p, dim, c;
long W[8];
int main(int argc, char **argv) {
  if (argc < 4 || argc > 11 || (atoi(argv[1]) != 2 && atoi(argv[1]) != 3) ||
      atoi(argv[2]) < 2 || atoi(argv[2]) > 257)
    return 2;
  dim = atoi(argv[1]);
  p = atoi(argv[2]);
  c = argc - 3;
  for (int i = 0; i < c; i++)
    W[i] = atol(argv[3 + i]);
  int N = 1;
  for (int k = 0; k < dim; k++)
    N *= p;
  int (*pt)[8][3] = malloc(sizeof(int) * p * 8 * 3);
  for (int i = 0; i < c; i++)
    for (int t = 0; t < p; t++) {
      long w = ((W[i] % p) + p) % p;
      if (dim == 3) {
        pt[t][i][0] = w * t % p;
        pt[t][i][1] = w * t % p * t % p;
        pt[t][i][2] = w * t % p * t % p * t % p;
      } else {
        pt[t][i][0] = t;
        pt[t][i][1] = w * t % p * t % p;
      }
    }
  char *any = calloc(N, 1);
  char *cv = malloc(N);
  double prodmiss = 1;
  int ntypes = 0;
  for (int i = 0; i < c; i++)
    for (int j = i; j < c; j++)
      for (int k = (dim == 3 ? j : 0); k < (dim == 3 ? c : 1); k++) {
        memset(cv, 0, N);
        for (int a = 0; a < p; a++)
          for (int b = 0; b < p; b++) {
            if (dim == 2) {
              int x = (pt[a][i][0] + pt[b][j][0]) % p,
                  y = (pt[a][i][1] + pt[b][j][1]) % p;
              cv[x * p + y] = 1;
            } else
              for (int d = 0; d < p; d++) {
                int x = (pt[a][i][0] + pt[b][j][0] + pt[d][k][0]) % p,
                    y = (pt[a][i][1] + pt[b][j][1] + pt[d][k][1]) % p,
                    z = (pt[a][i][2] + pt[b][j][2] + pt[d][k][2]) % p;
                cv[(x * p + y) * p + z] = 1;
              }
          }
        int cnt = 0;
        for (int v = 0; v < N; v++) {
          if (cv[v]) {
            cnt++;
            any[v] = 1;
          }
        }
        if (dim == 3)
          printf(" type(%ld,%ld,%ld) cov=%.4f\n", W[i], W[j], W[k],
                 (double)cnt / N);
        else
          printf(" type(%ld,%ld) cov=%.4f\n", W[i], W[j], (double)cnt / N);
        prodmiss *= 1 - (double)cnt / N;
        ntypes++;
      }
  int miss = 0;
  for (int v = 0; v < N; v++)
    if (!any[v])
      miss++;
  printf(
      "dim=%d p=%d types=%d observed_miss=%.6f independent_prediction=%.6f\n",
      dim, p, ntypes, (double)miss / N, prodmiss);
}
