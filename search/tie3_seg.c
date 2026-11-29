// Exhaustive k = 3 uniqueness check for n in [N0, N1), using a cache-blocked segmented
// sieve (blocks sized for the 9800X3D's 96 MB L3, one block per thread at a time).
//
// For each n: the minimum of e2 = ab + bc + ca over triples abc = n equals
// min over divisors a <= n^(1/3) of  n/a + a * (b + m/b),  m = n/a, b = largest divisor of
// m with b <= sqrt(m) (the 2-dimensional optimum, which is unique). Every triple is reached
// from its smallest side, so this is the global minimum. A tie means two different sorted
// triples attain it. Prints any tie; reports counts.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BLOCK 65536      // numbers per block; ~6 MB working set per thread

static uint32_t *primes; static int nprimes;

static void sieve_small(uint32_t lim) {
    uint8_t *c = calloc(lim + 1, 1); primes = malloc(sizeof(uint32_t) * (lim / 2 + 10)); nprimes = 0;
    for (uint32_t i = 2; i <= lim; i++) {
        if (c[i]) continue;
        primes[nprimes++] = i;
        for (uint64_t j = (uint64_t)i * i; j <= lim; j += i) c[j] = 1;
    }
    free(c);
}

static inline uint64_t isqrt64(uint64_t m) {
    uint64_t r = (uint64_t)sqrtl((long double)m);
    while (r * r > m) r--;
    while ((r + 1) * (r + 1) <= m) r++;
    return r;
}
static inline uint64_t icbrt64(uint64_t n) {
    uint64_t r = (uint64_t)cbrtl((long double)n);
    while (r * r * r > n) r--;
    while ((r + 1) * (r + 1) * (r + 1) <= n) r++;
    return r;
}

typedef struct { uint64_t p; uint8_t e; } PF;

int main(int argc, char **argv) {
    uint64_t N0 = strtoull(argv[1], 0, 10), N1 = strtoull(argv[2], 0, 10);
    uint32_t plim = (uint32_t)isqrt64(N1) + 1;
    sieve_small(plim);
    long ties = 0, checked = 0;
    uint64_t nblocks = (N1 - N0 + BLOCK - 1) / BLOCK;
    #pragma omp parallel reduction(+:ties, checked)
    {
        uint64_t *rem = malloc(sizeof(uint64_t) * BLOCK);
        PF (*fac)[16] = malloc(sizeof(PF[16]) * BLOCK);
        uint8_t *nf = malloc(BLOCK);
        uint64_t divs[20000];
        #pragma omp for schedule(dynamic, 1)
        for (uint64_t blk = 0; blk < nblocks; blk++) {
            uint64_t lo = N0 + blk * BLOCK, hi = lo + BLOCK; if (hi > N1) hi = N1;
            uint64_t len = hi - lo;
            for (uint64_t i = 0; i < len; i++) { rem[i] = lo + i; nf[i] = 0; }
            for (int t = 0; t < nprimes; t++) {
                uint64_t p = primes[t];
                if (p * p > hi) break;
                uint64_t start = (lo + p - 1) / p * p;
                for (uint64_t x = start; x < hi; x += p) {
                    uint64_t i = x - lo; uint8_t e = 0;
                    while (rem[i] % p == 0) { rem[i] /= p; e++; }
                    fac[i][nf[i]].p = p; fac[i][nf[i]].e = e; nf[i]++;
                }
            }
            for (uint64_t i = 0; i < len; i++) {
                uint64_t n = lo + i;
                if (n < 8) continue;
                if (rem[i] > 1) { fac[i][nf[i]].p = rem[i]; fac[i][nf[i]].e = 1; nf[i]++; }
                // divisors
                int nd = 1; divs[0] = 1;
                for (int f = 0; f < nf[i]; f++) {
                    int base = nd; uint64_t pk = 1;
                    for (int e = 1; e <= fac[i][f].e; e++) {
                        pk *= fac[i][f].p;
                        for (int j = 0; j < base; j++) divs[nd++] = divs[j] * pk;
                    }
                }
                uint64_t cb = icbrt64(n);
                unsigned __int128 best = ~(unsigned __int128)0;
                uint64_t ta[8][3]; int nt = 0;
                for (int j = 0; j < nd; j++) {
                    uint64_t a = divs[j];
                    if (a > cb) continue;
                    uint64_t m = n / a, r = isqrt64(m), b = 1;
                    for (int k = 0; k < nd; k++) {
                        uint64_t d = divs[k];
                        if (d <= r && d > b && m % d == 0) b = d;
                    }
                    uint64_t c = m / b;
                    unsigned __int128 v = (unsigned __int128)a * (b + c) + m;
                    // sort (a, b, c)
                    uint64_t s0 = a, s1 = b, s2 = c, tt;
                    if (s0 > s1) { tt = s0; s0 = s1; s1 = tt; }
                    if (s1 > s2) { tt = s1; s1 = s2; s2 = tt; }
                    if (s0 > s1) { tt = s0; s0 = s1; s1 = tt; }
                    if (v < best) { best = v; nt = 0; }
                    if (v == best) {
                        int dup = 0;
                        for (int q = 0; q < nt; q++) if (ta[q][0] == s0 && ta[q][1] == s1) dup = 1;
                        if (!dup && nt < 8) { ta[nt][0] = s0; ta[nt][1] = s1; ta[nt][2] = s2; nt++; }
                    }
                }
                checked++;
                if (nt > 1) {
                    ties++;
                    #pragma omp critical
                    printf("TIE n=%llu (%llu,%llu,%llu) (%llu,%llu,%llu)\n", (unsigned long long)n,
                           (unsigned long long)ta[0][0], (unsigned long long)ta[0][1], (unsigned long long)ta[0][2],
                           (unsigned long long)ta[1][0], (unsigned long long)ta[1][1], (unsigned long long)ta[1][2]);
                }
            }
        }
    }
    printf("checked %ld values of n in [%llu, %llu): ties %ld\n", checked,
           (unsigned long long)N0, (unsigned long long)N1, ties);
    return 0;
}
