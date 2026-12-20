// Search balanced normalized grids. The two primitive denominators may differ.
// All arithmetic fits in uint64_t since 2*50000^4 < 2^64.
#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string_view>
#include <vector>
using U = std::uint64_t;
struct Term { U c, d; }; // offset d/c^2

bool square(U n) {
    U a = static_cast<U>(std::sqrt(static_cast<double>(n)));
    while (a*a > n) --a;
    while ((a+1)*(a+1) <= n) ++a;
    return a*a == n;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    U limit = 0;
    std::string_view arg(argv[1]);
    auto [end, ec] = std::from_chars(arg.data(), arg.data()+arg.size(), limit);
    if (ec != std::errc() || end != arg.data()+arg.size() ||
        limit == 0 || limit > 50000) return 2;
    std::vector<Term> offsets;
    for (U m=2; m*m < limit; ++m) {
        for (U n=1+m%2; n<m && m*m+n*n<=limit; n+=2) {
            if (std::gcd(m,n)==1)
                offsets.push_back({m*m+n*n,4*m*n*(m*m-n*n)});
        }
    }
    auto less = [](Term a, Term b){return a.d*b.c*b.c < b.d*a.c*a.c;};
    std::sort(offsets.begin(), offsets.end(), less);
    U tested=0, extra=0, largest=0, triple=0, hits=0;
    for (size_t i=0; i<offsets.size(); ++i) {
        auto [a,p]=offsets[i];
        for (size_t j=i+1; j<offsets.size(); ++j) {
            auto [b,q]=offsets[j];
            U h=a*b, center=h*h, x=p*b*b, y=q*a*a;
            if (x>=y) return 3;
            // Compare by subtraction: x+2*y can overflow before the room test.
            if (2*y>=center-x) break;
            ++tested;
            U c=std::lcm(a,b);
            largest=std::max(largest,c);
            extra+=c>10000000;
            if (!square(center+x+y) || !square(center-x-y)) continue;
            ++triple;
            if (!square(center+x+2*y) || !square(center-x-2*y)) continue;
            ++hits;
            std::cout << "unverified_candidate " << a << ' ' << p << ' ' << b << ' ' << q << '\n';
        }
    }
    std::cout << "denominator " << limit << " offsets " << offsets.size()
              << " tested " << tested << " beyond_10m " << extra << " max_lcm " << largest
              << " three " << triple << " four " << hits << '\n';
}
