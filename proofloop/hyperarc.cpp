// Exhaustive k=20 GN50 finite diagnostic. Output the extremal even n for replay.
// Each bit of shifts[q] records primality of q + 6*i. q may be composite.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef _MSC_VER
#include <intrin.h>
#endif

constexpr unsigned N = 1u << 20;
using Mask = std::uint16_t;

unsigned first_bit(unsigned x) {
#ifdef _MSC_VER
    unsigned long index;
    _BitScanForward(&index, x);
    return index;
#else
    return __builtin_ctz(x);
#endif
}

unsigned weight(unsigned x) {
#ifdef _MSC_VER
    return __popcnt(x);
#else
    return __builtin_popcount(x);
#endif
}

unsigned minimum(unsigned n, const std::vector<unsigned>& primes, const std::vector<Mask>& shifts) {
    // Bit j of H[r][i] witnesses the three shifted complements i,j,r.
    Mask H[16][16] = {};
    for (auto p : primes) {
        unsigned r = (p / 2) % 16;
        unsigned v = shifts[n-p];
        if (!(v & (1u << r))) continue;
        for (unsigned u = v; u; u &= u-1)
            H[r][first_bit(u)] |= v;
    }
    unsigned lo = 16;
    for (unsigned i=0; i<16; ++i) {
        for (unsigned j=0; j<16; ++j) {
            if (i == j) continue;
            unsigned first = 0;
            for (unsigned t=0; t<16; ++t) first |= ((H[t][i] >> j) & 1u) << t;
            first &= ~((1u << i) | (1u << j));
            for (unsigned r=0; r<16; ++r)
                if (r != i && r != j)
                    lo = std::min(lo, weight(first & H[r][i] & ~(1u << r)));
        }
    }
    return lo;
}

int main() {
    std::vector<char> prime(2*N+96, 1);
    prime[0] = prime[1] = 0;
    for (unsigned i=2; i*i < prime.size(); ++i)
        if (prime[i])
            for (unsigned j=i*i; j<prime.size(); j+=i) prime[j] = 0;
    std::vector<unsigned> primes;
    for (unsigned p=5; p<N/2; p+=2)
        if (prime[p]) primes.push_back(p);
    std::vector<Mask> shifts(2*N);
    for (unsigned q=1; q<2*N; q+=2) {
        unsigned bits = 0;
        for (unsigned i=0; i<16; ++i) bits |= unsigned(prime[q+6*i]) << i;
        // All queries use three distinct indices.
        if (weight(bits) >= 3) shifts[q] = Mask(bits);
    }
    std::vector<unsigned> result(N/2);
    #pragma omp parallel for schedule(dynamic,64)
    for (int k=0; k<int(N/2); ++k)
        result[k] = minimum(N+2*k, primes, shifts);
    auto lo = *std::min_element(result.begin(), result.end());
    std::cout << "checked " << result.size() << " minimum " << lo << " at";
    for (unsigned k=0; k<result.size(); ++k)
        if (result[k] == lo) std::cout << ' ' << N+2*k;
    std::cout << '\n';
}
