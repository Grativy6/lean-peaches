#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <map>
#include <numeric>
#include <vector>
#include <cassert>
using namespace std;
using Z=int64_t;
using V=array<Z,6>;
using P=array<Z,2>;
using Mat=array<V,8>;
struct Case {vector<array<int,8>> s; Mat D;};
P dot(V a,V b){
 P p={0,0};
 for(int i=0;i<3;i++){
   p[0]+=a[i]*b[i]+a[i+3]*b[i+3];
   p[1]+=a[i]*b[i+3]+a[i+3]*b[i]+a[i+3]*b[i+3];
 }
 return p;
}
V absV(V v){
 for(auto i:v)if(i){if(i<0)for(auto &x:v)x=-x;break;}
 return v;
}
Mat normalize(Mat ans) {
 Z g=0;
 for(V v:ans)for(auto x:v)g=gcd(g,x);
 assert(g);
 for(auto& v:ans){v=absV(v);for(auto& x:v)x/=g;}
 sort(ans.begin(),ans.end());
 return ans;
}
Mat reconstruct(Case &c,array<int,8> key){
 Z m[8][14];
 for(int i=0;i<8;i++){
   for(int j=0;j<8;j++)m[i][j]=c.s[key[j]][i];
   for(int j=0;j<6;j++)m[i][8+j]=c.D[i][j];
 }
 Z d=1;
 for(int i=0;i<8;i++){
    int j=i;while(j<8&&!m[j][i])j++;
    assert(j<8);swap(m[i],m[j]);
    for(int k=0;k<8;k++)if(k!=i)for(int l=i+1;l<14;l++){
       Z t=m[k][l]*m[i][i]-m[k][i]*m[i][l];
       assert(t%d==0); m[k][l]=t/d;
    }
    d=m[i][i];
 }
 Mat ans;
 for(int i=0;i<8;i++)for(int j=0;j<6;j++)ans[i][j]=m[i][j+8];
 for(int i=0;i<8;i++)for(int j=0;j<6;j++){
    Z r=0;for(int k=0;k<8;k++)r+=c.s[key[k]][i]*ans[k][j];
    assert(r==c.D[i][j]*d);
 }
 return normalize(ans);
}
P square(P a){auto [x,y]=a;return {x*x+y*y,y*(2*x+y)};}
bool adjI(P r,P d){P a=square(r),b=square(d);return a[0]==5*b[0]&&a[1]==5*b[1];}
bool clique(vector<vector<int>> &graph,vector<int> vs,int k){
 if(k==0)return true;
 while(int(vs.size())>=k){
    int v=vs.back();vs.pop_back();
    vector<int> u;
    for(int j:vs)if(graph[v][j])u.push_back(j);
    if(clique(graph,u,k-1))return true;
 }
 return false;
}
bool regular(const vector<V>& h,P r,bool ico){
 int n=h.size(),k=ico?6:3;
 if(n<k)return false;
 vector<vector<int>> graph(n,vector<int>(n,0));vector<int> all;
 for(int i=0;i<n;i++){
    all.push_back(i);
    for(int j=i+1;j<n;j++){
       P d=dot(h[i],h[j]);
       if(ico?adjI(r,d):(d==P{}))graph[i][j]=graph[j][i]=1;
    }
 }
 return clique(graph,all,k);
}
int shapes(const Mat &m) {
 map<P,vector<V>> shells;
 for(int b=0;b<128;b++){
    V v{};
    for(int i=0;i<8;i++)for(int j=0;j<6;j++)v[j]+=(b>>i&1)?m[i][j]:-m[i][j];
    if(v!=V{})shells[dot(v,v)].push_back(v);
 }
 int flags=0;
 for(auto &e:shells){
    if(regular(e.second,e.first,false))flags|=1;
    if(regular(e.second,e.first,true))flags|=2;
 }
 return flags;
}
void print(const Mat&m){for(auto v:m)for(auto x:v)cout<<x<<' ';cout<<'\n';}
int main(int argc,char**argv){
 ifstream cases(argv[1]);
 map<int,Case> db;
 int i,n;
 while(cases>>i>>n){
  auto& c=db[i]; c.s.resize(n);
  for(auto& col:c.s)for(auto &x:col)cases>>x;
  for(auto& row:c.D)for(auto& x:row)cases>>x;
  assert(cases);
 }
 set<Mat> good;
 array<long long,4> counts{};long long k=0,pass=0;
 ofstream save;
 if(argc>2)save.open(argv[2]);
 while(cin>>i){
    array<int,8> key;
    for(auto& x:key)cin>>x;
    assert(cin);
    ++k;
    auto m=reconstruct(db.at(i),key);
    auto L=dot(m[0],m[0]);
    if(L==P{}||!all_of(m.begin(),m.end(),[&](V v){return dot(v,v)==L;}))continue;
    ++pass;
    if(!good.insert(m).second)continue;
    int f=shapes(m);
    counts[f]++;
    if(f==3){print(m);cout.flush();}
    if(save){save<<f;for(auto v:m)for(auto x:v)save<<' '<<x;save<<'\n';}
 }
 cerr<<"Screen "<<k<<" exact "<<pass<<" unique "<<good.size()<<" flags ";
 for(auto x:counts)cerr<<x<<" ";cerr<<endl;
}
