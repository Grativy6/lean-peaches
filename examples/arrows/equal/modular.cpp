// Independent filter in F_65537. It traverses the same family in
// reverse column order, then uses back substitution. A nonzero 7x7 binary determinant has
// magnitude at most 32 (append a row and column to make 8x8 signs).
#include <iostream>
#include <array>
#include <set>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
using I=int64_t;
constexpr I P=65537;
I rec[P];
using Row=array<I,6>;
using Mat=array<Row,7>;
set<Mat> controls;
int n,order[28],keys[7];
Mat given;
I total=0,independent=0,hits=0;

void test() {
    ++total;
    I a[7][7];
    for(int i=0;i<7;++i)for(int j=0;j<7;++j)
      a[i][j]=(order[keys[j]]>>i)&1;
    Mat x=given;
    for(int j=0;j<7;++j) {
        int i=j;
        while(i<7 && a[i][j]==0)++i;
        if(i==7)return;
        swap(a[i],a[j]);swap(x[i],x[j]);
        I inv=rec[a[j][j]];
        for(int k=j;k<7;++k)a[j][k]=a[j][k]*inv%P;
        for(auto& t:x[j])t=t*inv%P;
        for(int u=j+1;u<7;++u){
            I m=a[u][j];
            if(!m)continue;
            for(int k=j+1;k<7;++k)a[u][k]=(a[u][k]+(P-m)*a[j][k])%P;
            for(int k=0;k<6;++k)x[u][k]=(x[u][k]+(P-m)*x[j][k])%P;
        }
    }
    ++independent;
    I first=-1,second=-1;
    for(int i=6;i>=0;--i){
        for(int c=0;c<6;c++){
            I s=x[i][c];
            for(int k=i+1;k<7;k++)s+=(P-a[i][k])*x[k][c];
            x[i][c]=s%P;
        }
        I f=0,g=0;
        for(int j=0;j<3;j++){
            I u=x[i][j],v=x[i][3+j];
            f+=u*u+v*v;g+=v*(2*u+v);
        }
        f%=P;g%=P;
        if(first!=-1 && (first!=f||second!=g))return;
        first=f;second=g;
    }
    ++hits;
    for(auto& r:x){
        Row opposite;
        for(int j=0;j<6;j++)opposite[j]=(P-r[j])%P;
        r=min(r,opposite);
    }
    sort(x.begin(),x.end());
    controls.insert(x);
}
void build(int j,int bound){
    if(j<0){test();return;}
    for(int next=min(bound-1,j<2?n-1:n+11);next>=j;--next){
        keys[j]=next;build(j-1,next);
    }
}
int main(){
    rec[1]=1;
    for(I i=2;i<P;i++)rec[i]=(P-(P/i)*rec[P%i]%P)%P;
    for(I i=1;i<P;i++)assert(rec[i]*i%P==1);
    int mult;
    while(cin>>n>>mult){
        assert(n>=2 && n<=16);
        for(int i=0;i<n+12;i++)cin>>order[i];
        for(auto& r:given) for(auto& v:r){cin>>v;v=(v+P)%P;}
        assert(cin);
        build(6,n+12);
    }
    cerr<<"Modular check "<<total<<" selections, "<<independent<<" invertible, "<<hits<<" norm matches, "<<controls.size()<<" normalized residue matrices.\n";
    for(const auto& m:controls){
        for(auto& r:m)for(auto v:r)cout<<v<<' ';
        cout<<'\n';
    }
}
