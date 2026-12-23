// Check proper partial sums on the shorter side of the middle.
// Upward traversal uses Pascal. Downward traversal starts with
// independent binomial values and recovers each row by subtraction.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using Word=std::uint64_t;
constexpr unsigned lo=48, hi=65535;
struct Record {
    unsigned max_order=0, first=0;
    Word hash=0;
    bool operator==(const Record&) const = default;
};
Record inspect(unsigned n,const std::vector<Word>& a) {
    Record stat;
    unsigned m=std::bit_width(n)-1;
    unsigned threshold=n-3*m;
    for(unsigned j=0;j<n/2;++j){
        if(!a[j]) throw std::runtime_error("Unresolved zero word");
        unsigned v=std::countr_zero(a[j]);
        if(v>=threshold) throw std::runtime_error("High valuation outside center");
        if(v>stat.max_order){ stat.first=j; stat.max_order=v; }
        stat.hash=stat.hash*131+a[j];
    }
    return stat;
}
int main(){
    std::vector<Record> down(hi+1);
    {
        std::vector<Word> prev(hi/2);
        for(Word& w:prev) if(!(std::cin>>w)) return 2;
        for(unsigned n=hi;n>=lo;--n){
            down[n]=inspect(n,prev);
            Word value=0;
            for(unsigned j=0;j<(n-1)/2;++j){
                value=prev[j]-value;
                prev[j]=value;
            }
        }
    }
    std::vector<Word> a(hi/2);
    for(unsigned n=2;n<=hi;++n){
        if(n%2==0) a[n/2-1]=(n-2<64 ? Word{1}<<(n-2) : 0);
        for(unsigned j=n/2-1;j>0;--j) a[j]+=a[j-1];
        if(n<lo) continue;
        auto up=inspect(n,a);
        if(up!=down[n]) throw std::runtime_error("Opposite traversals disagree");
        std::cout<<n<<" "<<up.max_order<<" "<<up.first<<" "<<up.hash<<"\n";
    }
}
