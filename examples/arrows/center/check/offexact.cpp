#include <algorithm>
#include <memory>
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
void print(const Mat&m){for(auto v:m)for(auto x:v)cout<<x<<' ';cout<<'\n';}

struct Off{int n;V m[8],v[180];};
const int target[][6]={{1,1,1,0,0,0},{-1,-1,1,0,0,0},{-1,1,-1,0,0,0},
 {0,-1,0,0,1,-1},{0,0,-1,-1,0,1},{0,1,0,0,-1,-1}};
using M6=array<V,6>;
M6 invert(Off& o, int *a){
 Z z[6][12];Z den=1;
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)z[i][j]=o.v[a[i]][j],z[i][j+6]=target[i][j];
 for(int i=0;i<6;i++){
    int h=i;while(h<6&&!z[h][i])h++;
    assert(h<6);swap(z[i],z[h]);
    for(int k=0;k<6;k++)if(k!=i)for(int j=i+1;j<12;j++){
       __int128 r=(__int128)z[k][j]*z[i][i]-(__int128)z[k][i]*z[i][j];
       assert(r%den==0&&r/den<1000000000&&r/den>-1000000000);
       z[k][j]=r/den;
    }
    den=z[i][i];
 }
 M6 m;Z g=0;
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)g=gcd(g,m[i][j]=z[i][j+6]);
 for(auto& row:m)for(auto& t:row)t/=g;
 return m;
}
V apply6(const M6&m,const V&v){
 V result{};
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)result[j]+=m[i][j]*v[i];
 return result;
}
int main(int argc,char**argv){
 ifstream in(argv[1]);
 int id,n;auto cases=make_unique<Off[]>(7000);
 while(in>>id>>n){
    assert(n<90&&id<7000);
    auto&o=cases[id];o.n=n;
    for(auto& v:o.m)for(auto& x:v)in>>x;
    for(int i=0;i<2*n;i+=2)for(int j=0;j<6;j++){
        in>>o.v[i][j];o.v[i+1][j]=-o.v[i][j];
    }
 }
 long long total=0,eq=0,seen=0;int stats[4]{};
 int a[6];set<pair<int,Mat>> checked;
 while(cin>>id){
    for(auto&j:a)cin>>j;
    assert(cin);
    auto &o=cases[id];
    total++;
    M6 m=invert(o,a);Mat arrows;
    for(int i=0;i<8;i++)arrows[i]=apply6(m,o.m[i]);
    auto L=dot(arrows[0],arrows[0]);
    if(L==P{}||any_of(arrows.begin()+1,arrows.end(),[&](V v){return dot(v,v)!=L;}))continue;
    eq++;
    if(!checked.emplace(id,arrows).second)continue;
    seen++;
    map<P,vector<V>> shell;
    for(int i=0;i<o.n;i++){
        auto v=apply6(m,o.v[i*2]);
        assert(v!=V{});
        shell[dot(v,v)].push_back(v);
    }
    int f=0;
    for(auto&e:shell){
        if(regular(e.second,e.first,false))f|=1;
        if(regular(e.second,e.first,true))f|=2;
    }
    stats[f]++;
    if(f==3){cout<<"WITNESS!! "<<id<<" ";for(int j:a)cout<<j<<' ';print(arrows);cout.flush();}
 }
 cerr<<"raw "<<total<<" equal "<<eq<<" seen "<<seen<<" flags ";for(int x:stats)cerr<<x<<" ";cerr<<endl;
}
