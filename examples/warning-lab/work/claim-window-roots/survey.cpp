// Finite comparison with the Lean branch test. Keep exactly 64 low bits.
// Requires GCC or Clang and C++20. This program never certifies a missed branch.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
using Index = __uint128_t;
constexpr int digits = 63;
constexpr unsigned limit = 4096;
constexpr int node_budget = 2000000;
struct Survey {
    unsigned k, m;
    std::vector<Word> inverse;
    unsigned visited = 0, leaves = 0, unresolved = 0, tallest = 0;

    explicit Survey(unsigned a) : k(a), m(std::bit_width(a)-1), inverse(k+1) {
        for (unsigned j=1; j<=k; ++j) {
            const Word odd = j >> std::countr_zero(j);
            Word q = 1;
            // Divide binomial coefficients only by the odd part after
            // recording twos separately. After six doublings q is exact.
            for (int i=0; i<6; ++i) q *= 2-odd*q;
            if (odd*q != 1) std::abort();
            inverse[j] = q;
        }
    }

    Word ways(Index n) const {
        if (n<=k) return n>=64 ? 0 : (Word(1)<<unsigned(n));
        Word unit = 1, total = 1;
        int twos = 0;
        for (unsigned j=1; j<=k; ++j) {
            const Index num = n-j+1;
            const Word low=Word(num);
            const int z = low ? std::countr_zero(low) : 64+std::countr_zero(Word(num>>64));
            twos += z-std::countr_zero(j);
            if (twos<0) std::abort();
            unit *= Word(num>>z)*inverse[j];
            if (twos<64) total += unit<<twos;
        }
        return total;
    }

    void branch(Index r, unsigned a, Word A) {
        if (visited>=node_budget) {++unresolved;return;}
        ++visited;
        const Index other=r+(Index(1)<<(m+a));
        const Word T=ways(other);
        const unsigned d=std::countr_zero(T-A), v=std::countr_zero(A);
        if (v<std::min<unsigned>({digits,2*a+2,d})) return;
        if (a<=d && d<=2*a && d<=digits) {
            ++leaves;
            tallest=std::max(tallest,d);
            return;
        }
        if (a>=digits) {++unresolved;return;}
        branch(r,a+1,A);
        branch(other,a+1,T);
    }
    void print() {
        for (unsigned r=0;r<(1u<<m);++r) branch(r,0,ways(r));
        std::cout<<k<<" "<<leaves<<" "<<visited<<" "<<unresolved<<" "<<tallest<<"\n";
    }
};
int main(int argc,char **argv){
    unsigned start=argc>1?std::atoi(argv[1]):2, last=argc>2?std::atoi(argv[2]):512;
    if(start<2 || last<start || last>limit) return 2;
    for(unsigned k=start;k<=last;++k) Survey(k).print();
}
