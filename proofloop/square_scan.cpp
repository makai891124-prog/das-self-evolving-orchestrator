// Enumerate c and doubled products of integer right triangles.
// Each admissible offset is present by Euclid's primitive parametrization.
// The output is a finite search receipt. No inference beyond the printed bound.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string_view>
#include <vector>
using I = std::int64_t;

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::string_view arg(argv[1]);
    int limit = 0;
    auto [end, ec] = std::from_chars(arg.data(), arg.data()+arg.size(), limit);
    if (ec != std::errc() || end != arg.data()+arg.size() ||
        limit < 1 || limit > 10000000) return 2;
    std::vector<std::vector<I>> offsets(limit+1);
    for (I m=2; m*m < limit; ++m) {
        for (I n=1+(m%2); n<m && m*m+n*n<=limit; n+=2) {
            if (std::gcd(m,n)!=1) continue;
            I c=m*m+n*n, d=4*m*n*(m*m-n*n);
            for (I t=1; t*c<=limit; ++t) offsets[t*c].push_back(t*t*d);
        }
    }
    I total=0, rooms=0, thirds=0, hits=0, peak=0;
    for (I c=1; c<=limit; ++c) {
        auto& ds=offsets[c];
        if (ds.empty()) continue;
        std::sort(ds.begin(),ds.end());
        if (std::adjacent_find(ds.begin(),ds.end())!=ds.end()) return 3;
        total+=ds.size();
        peak=std::max(peak,I(ds.size()));
        for (size_t i=0; i<ds.size(); ++i) for (size_t j=i+1; j<ds.size(); ++j) {
            I x=ds[i], y=ds[j];
            if (x+2*y>=c*c) break;
            ++rooms;
            if (!std::binary_search(ds.begin()+j+1,ds.end(),x+y)) continue;
            if (!thirds) std::cout << "first_three " << c << ' ' << x << ' ' << y << '\n';
            ++thirds;
            if (!std::binary_search(ds.begin()+j+1,ds.end(),x+2*y)) continue;
            ++hits;
            std::cout << "unverified_candidate " << c << ' ' << x << ' ' << y << '\n';
        }
    }
    std::cout << "bound " << limit << " pairs " << total << " peak " << peak
              << " ordered " << rooms << " three " << thirds << " four " << hits << '\n';
}
