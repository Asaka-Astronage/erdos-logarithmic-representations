// Uncolored union Gamma = union of c curves gamma_i(t) = M_i (t,t^2,t^3) + h_i,
// fixed integer M_i,h_i (seeded), reduced mod p. Reports uncovered count/p^3,
// max R_3 (ordered, repetition), max |Gamma cap plane| over all planes
// (exhaustive) for small p.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned long long s = 1234567ULL;
static unsigned long long xr() {
  s ^= s << 13;
  s ^= s >> 7;
  s ^= s << 17;
  return s;
}
int main(int argc, char **argv) {
  if (argc < 4 || atoi(argv[1]) < 1 || atoi(argv[1]) > 8 || atoi(argv[2]) < 0 ||
      atoi(argv[2]) > 10000)
    return 2;
  for (int i = 3; i < argc; i++)
    if (atoi(argv[i]) < 2 || atoi(argv[i]) > 257)
      return 2;
  int c = atoi(argv[1]);
  int seed = atoi(argv[2]);
  s += seed * 7919;
  long M[8][3][3], H[8][3];
  for (int i = 0; i < c; i++) {
    for (int a = 0; a < 3; a++) {
      for (int b = 0; b < 3; b++)
        M[i][a][b] = xr() % 1000;
      H[i][a] = xr() % 1000;
    }
  }
  for (int ai = 3; ai < argc; ai++) {
    int p = atoi(argv[ai]);
    int n = 0;
    int (*G)[3] = malloc(sizeof(int) * 3 * c * p);
    for (int i = 0; i < c; i++)
      for (int t = 0; t < p; t++) {
        long m[3] = {t % p, (long)t * t % p, (long)t * t % p * t % p};
        for (int a = 0; a < 3; a++) {
          long v = H[i][a];
          for (int b = 0; b < 3; b++)
            v += M[i][a][b] * m[b];
          G[n][a] = ((v % p) + p) % p;
        }
        n++;
      }
    // dedupe points
    int P3 = p * p * p;
    char *seen = calloc(P3, 1);
    int m2 = 0;
    for (int k = 0; k < n; k++) {
      int id = (G[k][0] * p + G[k][1]) * p + G[k][2];
      if (!seen[id]) {
        seen[id] = 1;
        G[m2][0] = G[k][0];
        G[m2][1] = G[k][1];
        G[m2][2] = G[k][2];
        m2++;
      }
    }
    n = m2;
    int *cnt = calloc(P3, sizeof(int));
    for (int a = 0; a < n; a++)
      for (int b = 0; b < n; b++) {
        int x = (G[a][0] + G[b][0]) % p, y = (G[a][1] + G[b][1]) % p,
            z = (G[a][2] + G[b][2]) % p;
        for (int d = 0; d < n; d++) {
          cnt[(((x + G[d][0]) % p) * p + (y + G[d][1]) % p) * p +
              (z + G[d][2]) % p]++;
        }
      }
    int unc = 0, mx = 0;
    for (int i = 0; i < P3; i++) {
      if (!cnt[i])
        unc++;
      if (cnt[i] > mx)
        mx = cnt[i];
    }
    // max plane incidence: planes a.x=b with a in projective normals
    int mp = 0;
    int *hit = malloc(sizeof(int) * p);
    for (int a0 = 0; a0 < p; a0++)
      for (int a1 = 0; a1 < p; a1++)
        for (int a2 = 0; a2 < p; a2++) {
          // normalize: first nonzero coord =1
          if (a0 == 0 && a1 == 0 && a2 == 0)
            continue;
          int f = a0 ? a0 : (a1 ? a1 : a2);
          if (f != 1)
            continue;
          memset(hit, 0, sizeof(int) * p);
          for (int k = 0; k < n; k++) {
            int v = (a0 * G[k][0] + a1 * G[k][1] + a2 * G[k][2]) % p;
            if (++hit[v] > mp)
              mp = hit[v];
          }
        }
    printf("c=%d seed=%d p=%d |G|=%d uncovered=%d frac=%.5f maxR3=%d "
           "maxPlane=%d\n",
           c, seed, p, n, unc, (double)unc / P3, mx, mp);
    free(G);
    free(seen);
    free(cnt);
    free(hit);
  }
}
