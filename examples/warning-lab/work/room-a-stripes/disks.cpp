// Local degree of F_k(a+2^d T), after removal of its common power of 2.
// Evaluate the Lagrange weights by Pascal addition. No evaluation of S_k(n).
// Arithmetic is in Z/2^64. If the first unit is invisible, refuse the row.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using U=std::uint64_t;
constexpr int W=64;
static U inverse(U x){
    if(!(x&1))throw std::logic_error("odd divisor required");
    U v=x;
    for(int j=0;j<5;j++)v*=2-x*v;
    if(x*v!=1)throw std::logic_error("bad division");
    return v;
}
struct Node {int degree, content, index;};
struct Row {
    int k;
    std::array<U,W> w{};
    U visits=0;
    int depth=0,largest=0,widest=0,loss=0;
    explicit Row(int n,const std::array<U,W>& choose):k(n){
        for(int i=0;i<W;i++) w[i]=(i&1 ? -choose[i] : choose[i])<<i;
    }
    Node disk(U a,int d) {
        if(d>62 || a>=(U(1)<<d))throw std::runtime_error("depth or center");
        ++visits;
        depth=std::max(d,depth);
        const int n=a>U(k)?0:1+int((U(k)-a)>>d);
        int lowest=a<W?std::countr_zero(w[a]):W, last=0;
        // Modulo 2^W ignore terms with cost >= W. Only outside poles
        // contribute positive powers of T after multiplication by T.
        std::array<U,W> terms{};
        for(int j=0; j<std::min(W,lowest) && j<=k; ++j){
            if(!w[j] || U(j)==a)continue;
            const U diff=a>U(j)?a-j:U(j)-a;
            const int v=std::countr_zero(diff), h=d-v;
            if(h<=0)continue;
            int cost=std::countr_zero(w[j])+h;
            if(cost>lowest || cost>=W)continue;
            const U ratio=(a>U(j)?U(1):U(-1))*(inverse(diff>>v)<<h);
            U z=w[j];
            for(int power=1; cost<W && cost<=lowest;cost+=h,++power) {
                z*=ratio;
                terms[power]+=z;
            }
        }
        for(int power=1;power<W && power<=lowest;++power){
            int v=std::countr_zero(terms[power]);
            if(v<=lowest && v<W){lowest=v;last=power;}
        }
        if(lowest==W)throw std::runtime_error("insufficient precision");
        largest=std::max(largest,lowest);
        widest=std::max(widest,last);
        if(n-1+last<0)throw std::logic_error("negative degree");
        return {n-1+last,lowest,last};
    }
    int walk(U a,int d,Node node) {
        if(node.degree<=1)return node.degree;
        const U right=a+(U(1)<<d);
        auto even=disk(a,d+1),odd=disk(right,d+1);
        const int drop=node.degree-even.degree-odd.degree;
        if(drop<0)throw std::logic_error("degree increased");
        if(drop){
            std::cerr<<k<<' '<<a<<' '<<d<<' '<<drop<<' '<<node.degree<<' '<<even.degree<<' '<<odd.degree
                     <<' '<<node.content<<' '<<even.content<<' '<<odd.content
                     <<' '<<node.index<<' '<<even.index<<' '<<odd.index<<'\n';
            loss+=drop;
        }
        int left=walk(a,d+1,even);
        return left+walk(right,d+1,odd);
    }
};
int main(int argc,char **argv){
    if(argc!=3)return 2;
    const int start=std::stoi(argv[1]),stop=std::stoi(argv[2]);
    if(start<1||stop<start||stop>1000000)return 2;
    std::array<U,W> choose{1};
    for(int k=1;k<=stop;k++){
        for(int i=std::min(W-1,k);i>=1;i--)choose[i]+=choose[i-1];
        if(k<start)continue;
        try{
            Row r(k,choose);
            auto root=r.disk(0,0);
            if(root.degree!=k)throw std::logic_error("degree of root");
            const int count=r.walk(0,0,root);
            if(count+r.loss!=k)throw std::logic_error("conservation");
            std::cout<<k<<' '<<count<<' '<<r.visits<<' '<<r.depth<<' '<<r.largest<<' '<<r.widest<<'\n';
        }catch(const std::exception& e){
            std::cerr<<"NO COUNT for k="<<k<<": "<<e.what()<<'\n';
            return 1;
        }
    }
}
