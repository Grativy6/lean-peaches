// Exact inversion of a 7 x 7 binary matrix on seven independent rows.
// Inputs on the right are six integer columns representing xyz in Q(phi).
#include <iostream>
#include <cstdint>
#include <array>
#include <algorithm>
#include <cassert>
using namespace std;
using Z=int64_t;
int k,m,columns[28],chosen[7];
Z coord[7][6];
Z tested=0,full=0,fit=0;
array<Z,2> norm(const Z* a) {
    Z b=a[3]*a[3]+a[4]*a[4]+a[5]*a[5];
    return {a[0]*a[0]+a[1]*a[1]+a[2]*a[2]+b,
            b+2*(a[0]*a[3]+a[1]*a[4]+a[2]*a[5])};
}
void solve() {
    ++tested;
    Z a[7][13];
    for(int j=0;j<7;j++){
        for(int i=0;i<7;i++)a[j][i]=(columns[chosen[i]]>>j)&1;
        for(int i=0;i<6;i++)a[j][7+i]=coord[j][i];
    }
    Z last=1;
    for(int i=0;i<7;i++){
        int h=i;
        while(h<7 && !a[h][i])++h;
        if(h==7)return;
        if(h!=i)swap(a[h],a[i]);
        const Z piv=a[i][i];
        for(int j=0;j<7;j++)if(j!=i) {
            const Z b=a[j][i];
            for(int t=i+1;t<13;t++) {
                const Z v=a[j][t]*piv-b*a[i][t];
                assert(v%last==0);
                a[j][t]=v/last;
            }
        }
        last=piv;
    }
    ++full;
    auto c=norm(&a[0][7]);
    if(c[0]==0)return;
    for(int i=1;i<7;i++)if(norm(&a[i][7])!=c)return;
    for(int i=0;i<7;i++)for(int t=0;t<6;t++) {
        Z v=0;
        for(int j=0;j<7;j++) if((columns[chosen[j]]>>i)&1) v+=a[j][t+7];
        assert(v==last*coord[i][t]);
    }
    ++fit;
    cout<<last;
    for(auto& row:a)for(int i=7;i<13;i++)cout<<" "<<row[i];
    cout<<"\n";
}
void choose(int pos,int start) {
    if(pos==7){solve();return;}
    int stop=min(pos<2?k:k+12,k+12-6+pos);
    for(int i=start;i<stop;i++){
        chosen[pos]=i;
        choose(pos+1,i+1);
    }
}
int main(){
    int n=0;
    while(cin>>k>>m){
        assert(k>=2 && k<=16);
        for(int i=0;i<12+k;i++)cin>>columns[i];
        for(auto& row:coord)for(Z& w:row)cin>>w;
        assert(cin);
        choose(0,0);
        ++n;
    }
    cerr<<n<<" classes, "<<tested<<" selections, "<<full<<" invertible, "<<fit<<" equal length\n";
}
