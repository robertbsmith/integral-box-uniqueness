// Independent check of the k = 3 search: enumerate EVERY sorted triple a <= b <= c with
// abc = n (no best-completion shortcut), find the minimum of ab + bc + ca, and report any n
// where two different triples attain it. Segmented sieve with cache-sized blocks.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define BLOCK 65536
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
static int cmpu(const void *x, const void *y) {
    uint64_t a = *(const uint64_t *)x, b = *(const uint64_t *)y; return a < b ? -1 : a > b;
}

int main(int argc, char **argv) {
    uint64_t N0 = strtoull(argv[1], 0, 10), N1 = strtoull(argv[2], 0, 10);
    sieve_small((uint32_t)sqrtl((long double)N1) + 2);
    long ties = 0, checked = 0;
    uint64_t nblocks = (N1 - N0 + BLOCK - 1) / BLOCK;
    #pragma omp parallel reduction(+:ties, checked)
    {
        uint64_t *rem = malloc(8 * BLOCK);
        uint64_t (*fp)[16] = malloc(sizeof(uint64_t[16]) * BLOCK);
        uint8_t (*fe)[16] = malloc(16 * BLOCK);
        uint8_t *nf = malloc(BLOCK);
        uint64_t divs[20000];
        #pragma omp for schedule(dynamic, 1)
        for (uint64_t blk = 0; blk < nblocks; blk++) {
            uint64_t lo = N0 + blk * BLOCK, hi = lo + BLOCK; if (hi > N1) hi = N1;
            for (uint64_t i = 0; i < hi - lo; i++) { rem[i] = lo + i; nf[i] = 0; }
            for (int t = 0; t < nprimes; t++) {
                uint64_t p = primes[t]; if (p * p > hi) break;
                for (uint64_t x = (lo + p - 1) / p * p; x < hi; x += p) {
                    uint64_t i = x - lo; uint8_t e = 0;
                    while (rem[i] % p == 0) { rem[i] /= p; e++; }
                    fp[i][nf[i]] = p; fe[i][nf[i]] = e; nf[i]++;
                }
            }
            for (uint64_t i = 0; i < hi - lo; i++) {
                uint64_t n = lo + i; if (n < 8) continue;
                if (rem[i] > 1) { fp[i][nf[i]] = rem[i]; fe[i][nf[i]] = 1; nf[i]++; }
                int nd = 1; divs[0] = 1;
                for (int f = 0; f < nf[i]; f++) {
                    int base = nd; uint64_t pk = 1;
                    for (int e = 1; e <= fe[i][f]; e++) { pk *= fp[i][f]; for (int j = 0; j < base; j++) divs[nd++] = divs[j] * pk; }
                }
                qsort(divs, nd, 8, cmpu);
                uint64_t best = UINT64_MAX; int count = 0;
                for (int x = 0; x < nd; x++) {
                    uint64_t a = divs[x];
                    if (a > n / a / a) break;                 // a^3 <= n
                    uint64_t m = n / a;
                    for (int y = x; y < nd; y++) {
                        uint64_t b = divs[y];
                        if (b > m / b) break;                 // b^2 <= m
                        if (m % b) continue;
                        uint64_t c = m / b, s = a * b + b * c + c * a;
                        if (s < best) { best = s; count = 1; } else if (s == best) count++;
                    }
                }
                checked++;
                if (count > 1) {
                    ties++;
                    #pragma omp critical
                    printf("TIE n=%llu e2=%llu count=%d\n", (unsigned long long)n, (unsigned long long)best, count);
                }
            }
        }
    }
    printf("checked %ld values in [%llu, %llu): ties %ld\n", checked, (unsigned long long)N0, (unsigned long long)N1, ties);
    return 0;
}
