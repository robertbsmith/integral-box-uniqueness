// Exhaustive search for non-unique minimum-surface integral boxes
// (Rotgé–Tenenbaum, arXiv:2602.02349).
//
// For a box with integer sides x_1..x_k and volume n, half the surface is
// S = n * sum(1/x_i). Write a box as (d, rest) where rest is a (k-1)-box of
// volume e = n/d. Then S = e + d * S(rest), so
//     S_k(n) = min over d | n of  e + d * S_{k-1}(e),   S_1(n) = 1.
// The optimal ordered tuples are counted alongside, together with the sums
// H = sum over optimal tuples of h(tuple) and H2 = sum of h(tuple)^2, where
// h(tuple) = sum_i w(x_i) is a random hash of the multiset of sides.
// If exactly one multiset is optimal, h is constant over optimal tuples and
// A*H2 == H^2. If two or more are optimal, the difference is
// sum_{i<j} A_i A_j (h_i - h_j)^2, which is nonzero mod p except with
// negligible probability. All arithmetic is mod p = 2^61 - 1.
//
// Usage: ties N KMAX   (CONTROL=1 makes every box optimal, as a test)

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
static const uint64_t P = (1ULL << 61) - 1;

static inline uint64_t mulm(uint64_t a, uint64_t b) {
    u128 z = (u128)a * b;
    uint64_t lo = (uint64_t)(z & P), hi = (uint64_t)(z >> 61);
    uint64_t r = lo + hi;
    return r >= P ? r - P : r;
}
static inline uint64_t addm(uint64_t a, uint64_t b) {
    uint64_t r = a + b;
    return r >= P ? r - P : r;
}
static inline uint64_t subm(uint64_t a, uint64_t b) { return a >= b ? a - b : a + P - b; }

static uint64_t splitmix(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return (x ^ (x >> 31)) % P;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: ties N KMAX\n"); return 1; }
    uint32_t N = (uint32_t)atol(argv[1]);
    int KMAX = atoi(argv[2]);
    int control = getenv("CONTROL") != NULL;

    // smallest prime factor sieve
    uint32_t *spf = calloc((size_t)N + 1, sizeof *spf);
    for (uint32_t i = 2; i <= N; i++)
        if (!spf[i])
            for (uint64_t j = i; j <= N; j += i)
                if (!spf[j]) spf[j] = i;

    size_t sz = (size_t)N + 1;
    uint64_t *S0 = malloc(sz * 8), *A0 = malloc(sz * 8), *H0 = malloc(sz * 8), *Q0 = malloc(sz * 8);
    uint64_t *S1 = malloc(sz * 8), *A1 = malloc(sz * 8), *H1 = malloc(sz * 8), *Q1 = malloc(sz * 8);
    uint64_t *W = malloc(sz * 8);
    if (!spf || !S0 || !S1 || !W) { fprintf(stderr, "out of memory\n"); return 1; }
    for (uint32_t n = 1; n <= N; n++) {
        W[n] = splitmix(n);
        S0[n] = control ? 0 : 1; A0[n] = 1; H0[n] = W[n]; Q0[n] = mulm(W[n], W[n]);
    }

    for (int k = 2; k <= KMAX; k++) {
        long ties = 0;
        #pragma omp parallel for schedule(dynamic, 4096) reduction(+:ties)
        for (uint32_t n = 1; n <= N; n++) {
            // enumerate divisors of n
            uint32_t divs[4096]; int nd = 1; divs[0] = 1;
            uint32_t m = n;
            while (m > 1) {
                uint32_t p = spf[m], e = 0;
                while (m % p == 0) { m /= p; e++; }
                int base = nd; uint64_t pk = 1;
                for (uint32_t t = 1; t <= e; t++) {
                    pk *= p;
                    for (int i = 0; i < base; i++) divs[nd++] = divs[i] * (uint32_t)pk;
                }
            }
            uint64_t best = UINT64_MAX, a = 0, h = 0, q = 0;
            for (int i = 0; i < nd; i++) {
                uint32_t d = divs[i], e = n / d;
                uint64_t c = control ? 0 : (uint64_t)e + (uint64_t)d * S0[e];
                if (c < best) { best = c; a = 0; h = 0; q = 0; }
                if (c == best) {
                    uint64_t w = W[d], A = A0[e], H = H0[e], Q = Q0[e];
                    a = addm(a, A);
                    h = addm(h, addm(mulm(A, w), H));
                    // sum (w + h_rest)^2 = A w^2 + 2 w H + Q
                    q = addm(q, addm(addm(mulm(A, mulm(w, w)), mulm(2 * w % P, H)), Q));
                }
            }
            S1[n] = best; A1[n] = a; H1[n] = h; Q1[n] = q;
            if (subm(mulm(a, q), mulm(h, h)) != 0) {
                ties++;
                if (!control) {
                    #pragma omp critical
                    printf("TIE n=%u k=%d half_surface=%llu\n", n, k, (unsigned long long)best);
                }
            }
        }
        fprintf(stderr, "k=%d done, flagged %ld\n", k, ties);
        fflush(stdout);
        uint64_t *t;
        t = S0; S0 = S1; S1 = t; t = A0; A0 = A1; A1 = t;
        t = H0; H0 = H1; H1 = t; t = Q0; Q0 = Q1; Q1 = t;
    }
    return 0;
}
