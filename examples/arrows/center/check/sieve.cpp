// Enumerate all choices of eight independent columns on 8 sample vertices.
// Work in F_1009[phi]/(phi^2-phi-1). Real equalities imply these residue equalities.
#include <cstdint>
#include <iostream>
#include <sstream>
#include <vector>
#include <array>
#include <cassert>
#include <algorithm>
#include <omp.h>
using namespace std;
constexpr int P=1009, MAX=300;
int inv[P];
struct Problem {
 int id,n;
 int8_t a[8][MAX];
 int D[8][6];
};
struct Solver{
 const Problem &p;
 int id[8];
 uint64_t pref=0,passed=0,survived=0;
 vector<array<int,8>> hits;
 struct Mat { int a[8][MAX]; int d[8][6]; };
 Mat mat[7];
 explicit Solver(const Problem& p):p(p) {}
 static int mod(int x){return (x%P+P)%P;}
 static array<int,2> norm(int* a) {
   int u=0,v=0;
   for(int i=0;i<3;i++){int x=a[i],y=a[i+3];u+=x*x+y*y;v+=y*(2*x+y);}
   return {u%P,v%P};
 }
 bool test() const {
    int a[8][14];
    for(int i=0;i<8;i++){
        for(int j=0;j<8;j++)a[i][j]=mod(p.a[i][id[j]]);
        for(int j=0;j<6;j++)a[i][j+8]=mod(p.D[i][j]);
    }
    for(int i=0;i<8;i++){
        int k=i;while(k<8&&!a[k][i])k++;
        if(k==8)return false;
        swap(a[i],a[k]);int v=inv[a[i][i]];
        for(int j=i+1;j<14;j++)a[i][j]=(a[i][j]*v)%P;
        for(int k=i+1;k<8;k++){
            int w=P-a[k][i];
            for(int j=i+1;j<14;j++)a[k][j]=(a[k][j]+w*a[i][j])%P;
        }
    }
    array<int,2> target{};
    for(int i=7;i>=0;i--){
        for(int j=0;j<6;j++){
            int sum=a[i][8+j];
            for(int l=i+1;l<8;l++)sum+=(P-a[i][l])*a[l][8+j];
            a[i][8+j]=sum%P;
        }
        auto v=norm(a[i]+8);
        if(i==7)target=v;else if(v!=target)return false;
    }
    return true;
 }
 // Rows r,s are left after eliminating six variables. When adding columns x,y,
 // the two new answers have the same determinant denominator by Cramer's rule.
 void paircheck(Mat &a,int b){
    ++pref;
    auto nr=norm(a.d[6]), ns=norm(a.d[7]);
    int z[6];for(int j=0;j<6;j++)z[j]=mod(a.d[6][j]-a.d[7][j]);
    auto g=norm(z);
    for(int k=0;k<2;k++)g[k]=mod(g[k]-nr[k]-ns[k]);
    int u[MAX],v[MAX];
    for(int i=b;i<p.n;i++){
        int x=a.a[6][i],y=a.a[7][i];
        int a1=x*x%P,b1=y*y%P,c1=x*y%P;
        u[i]=(a1*ns[0]+b1*nr[0]+c1*g[0])%P;
        v[i]=(a1*ns[1]+b1*nr[1]+c1*g[1])%P;
    }
    for(int i=b;i<p.n-1;i++)for(int j=i+1;j<p.n;j++)
      if(u[i]==u[j]&&v[i]==v[j]&&
       (a.a[6][i]*a.a[7][j]-a.a[6][j]*a.a[7][i])%P!=0){
          ++passed;id[6]=i;id[7]=j;
          if(test()){++survived;array<int,8> h;copy(id,id+8,h.begin());hits.push_back(h);}
       }
 }
 void step(int d,int b) {
    auto& M=mat[d];
    if(d==6){paircheck(M,b);return;}
    auto& N=mat[d+1];
    for(int i=b;i<=p.n+d-8;i++){
       int r=d;while(r<8&&!M.a[r][i])r++;
       if(r==8)continue;
       id[d]=i;
       int w=inv[M.a[r][i]];
       for(int k=d+1;k<8;k++){
           int l=(k==r?d:k);int q=P-M.a[l][i]*w%P;
           for(int j=i+1;j<p.n;j++)N.a[k][j]=(M.a[l][j]+q*M.a[r][j])%P;
           for(int j=0;j<6;j++)N.d[k][j]=(M.d[l][j]+q*M.d[r][j])%P;
       }
       step(d+1,i+1);
    }
 }
 // A job fixes its first two indices.
 void run(int x,int y){
    for(int i=0;i<8;i++){
       for(int j=0;j<p.n;j++)mat[0].a[i][j]=mod(p.a[i][j]);
       for(int j=0;j<6;j++)mat[0].d[i][j]=mod(p.D[i][j]);
    }
    for(int d=0;d<2;d++){
      int i=d?y:x;id[d]=i;auto& M=mat[d];auto& N=mat[d+1];
      int r=d;while(r<8&&!M.a[r][i])r++;
      if(r==8)return;
      int w=inv[M.a[r][i]];
      for(int k=d+1;k<8;k++){
        int l=(k==r?d:k);int q=P-M.a[l][i]*w%P;
        for(int j=i+1;j<p.n;j++)N.a[k][j]=(M.a[l][j]+q*M.a[r][j])%P;
        for(int j=0;j<6;j++)N.d[k][j]=(M.d[l][j]+q*M.d[r][j])%P;
      }
    }
    step(2,y+1);
 }
};
int main(){
 inv[1]=1;for(int i=2;i<P;i++)inv[i]=P-(P/i)*inv[P%i]%P;
 for(int i=1;i<P;i++)assert(inv[i]*i%P==1);
 Problem p{};
 while(cin>>p.id>>p.n){
    assert(p.n<MAX);
    for(int j=0;j<p.n;j++)for(int i=0;i<8;i++){
        int v;cin>>v;p.a[i][j]=v;
    }
    for(auto& r:p.D) for(auto& v:r) cin>>v;
    assert(cin);
    vector<pair<int,int>> todo;
    for(int j=1;j<=p.n-7;j++)for(int i=0;i<j;i++)todo.emplace_back(i,j);
    uint64_t pref=0,passed=0,survived=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:pref,passed,survived)
    for(int t=0;t<(int)todo.size();t++){
       Solver s(p);s.run(todo[t].first,todo[t].second);
       pref+=s.pref;passed+=s.passed;survived+=s.survived;
       if(s.survived){
        ostringstream text;for(const auto& h:s.hits){text<<p.id;for(int j:h)text<<' '<<j;text<<'\n';}
        #pragma omp critical
        cout<<text.str();
       }
    }
    cout.flush();
    cerr<<p.id<<" "<<p.n<<" "<<pref<<" "<<passed<<" "<<survived<<"\n";
 }
}
