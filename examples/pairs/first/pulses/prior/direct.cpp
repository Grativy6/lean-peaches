// Independent direct scan of the two-bit score. Positions 1..N inclusive.
// Short periods use adjacent equality runs. Long periods index a prefix at
// the first low hit, then check literal equality in both directions.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <vector>

using Score = std::vector<unsigned char>;
using Run = std::tuple<int,int,int>;

Score music(int n) {
    // Euler's sieve: mark each composite with its least prime factor.
    std::vector<int> least(n+1), ps;
    Score a(n+1);
    for(int i=2; i<=n; ++i) {
        if(!least[i]) {least[i]=i; ps.push_back(i);}
        for(int p: ps) {
            if(p>least[i] || p>n/i) break;
            least[p*i]=p;
        }
        int k=static_cast<int>(ps.size());
        a[i]=(least[i]==i) + 2*(k>=2 && least[k]==k);
    }
    return a;
}

std::vector<Run> scan(const Score &a,int cutoff) {
    const int n=static_cast<int>(a.size())-1;
    std::vector<Run> out;
    auto take=[&](int s,int w) {
        int mask=0,hits=0;
        for(int i=s;i<s+w;i++) { mask|=a[i]; hits+=a[i]&1; }
        if(mask==3) out.emplace_back(s,w,hits);
    };
    for(int w=1;w<cutoff;++w) {
        int len=0;
        for(int x=1;x<=n-w;++x) {
            len=(a[x]==a[x+w]) ? len+1 : 0;
            if(len>=2*w) take(x+1-2*w,w);
        }
    }
    // The first low hit p must be followed by an equal substring at p+w
    // for at least w positions. Hash collisions only add candidate pairs.
    std::unordered_map<std::uint64_t,std::vector<int>> seen;
    for(int q=1;q+cutoff<=n;++q) {
        if(!(a[q]&1)) continue;
        std::uint64_t sig=0;
        for(int x=q;x<q+cutoff;++x) sig=sig*1000003u+a[x]+1;
        auto &bucket=seen[sig];
        for(int p:bucket) {
            int w=q-p;
            if(w<cutoff || q+w>n || a[q+w]!=a[p]) continue;
            int before=0, after=0;
            while(before<w-1 && p-before>1 && !(a[p-before-1]&1)
                  && a[p-before-1]==a[q-before-1]) ++before;
            while(after<2*w && q+after<=n && a[p+after]==a[q+after]) ++after;
            for(int s=p-before;s<=p+after-2*w;++s) take(s,w);
        }
        bucket.push_back(q);
    }
    std::sort(out.begin(),out.end());
    return out;
}

int main() {
    // Exercise the long-period route against a literal search, including
    // initial rests and arbitrary high notes outside the prime example.
    Score toy(181);
    for(int j=0;j<3;++j) {
        toy[7+27*j]=1; toy[15+27*j]=2; toy[26+27*j]=3;
    }
    for(const Score &a : {toy,music(1024)}) {
        auto explicit_runs=scan(a,static_cast<int>(a.size()));
        if(explicit_runs.empty() || explicit_runs!=scan(a,4))
            throw std::logic_error("prefix check failed");
    }
    auto a=music(10000000);
    auto runs=scan(a,96);
    std::cout << "All starts and periods in [1,10000000], both voices audible.\n";
    std::cout << "Triples: " << runs.size() << "\n";
    for(auto [s,w,h]:runs) std::cout<<"start="<<s<<" width="<<w<<" low_hits="<<h<<"\n";
}
