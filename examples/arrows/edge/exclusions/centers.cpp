// First pass over every pair of positions. Use a 6-bit digit per coordinate
// for a lossless midpoint key. Each centered position is in units of 1/4.
#include <bits/stdc++.h>
using namespace std;
using Coords = array<int,9>;
using Sq = array<int,4>;
using Key = unsigned long long;
struct Entry { Sq r; unsigned short a,b; };
struct Pair { unsigned short a,b; };
Sq sq(const Coords& x,const Coords& y){
    Sq r{};
    for(int i=0;i<9;i+=3){
        int a=x[i]-y[i],b=x[i+1]-y[i+1],c=x[i+2]-y[i+2];
        r[0]+=a*a+5*b*b+2*c*c; r[1]+=2*a*b; r[2]+=2*a*c;r[3]+=2*b*c;
    }
    return r;
}
int main(){
 vector<Coords> v;vector<Key> loc;
 Coords x;
 while(cin>>x[0]){
    for(int i=1;i<9;i++)cin>>x[i];
    assert(cin);v.push_back(x);
    Key z=0;for(int a:x){assert(abs(a)<=15);z=z*64+(15+a);}loc.push_back(z);
 }
 int n=v.size();assert(n==6029);
 unordered_map<Key,unsigned> index;
 vector<int> start{0};
 for(int i=1;i<n;i++)for(int j=0;j<i;j++){
    auto [p,added]=index.emplace(loc[i]+loc[j],index.size()+1);
    if(added)start.push_back(0);
    ++start[p->second];
 }
 partial_sum(start.begin(),start.end(),start.begin());
 vector<Pair> a(start.back());
 for(unsigned short i=1;i<n;i++)for(unsigned short j=0;j<i;j++)
    a[--start[index.at(loc[i]+loc[j])]]={i,j};
 int big=0,tested=0,res=0;
 vector<Entry> data;
 for(auto [key,i]:index){
    int from=start[i],to=i+1<start.size()?start[i+1]:a.size();
    if(to-from<23)continue; // 10+6+4+3 distinct pairs
    ++big;
    data.clear();
    for(int j=from;j<to;j++)data.push_back({sq(v[a[j].a],v[a[j].b]),a[j].a,a[j].b});
    sort(data.begin(),data.end(),[](auto&u,auto&w){return u.r<w.r;});
    map<Sq,int> cnt;
    for(int j=0,k;j<data.size();j=k){
       for(k=j+1;k<data.size()&&data[k].r==data[j].r;k++);
       if(k-j>=3)cnt[data[j].r]=k-j;
    }
    for(auto [d,c]:cnt){
       if(c<10)continue;
       ++tested;
       auto scale=[&](int u,int k,int needed){
          Sq r={u*d[0]-5*d[1],u*d[1]-d[0],u*d[2]-5*d[3],u*d[3]-d[2]};
          for(int& t:r){if(t%k)return false;t/=k;}
          return cnt.count(r)&&cnt.at(r)>=needed;
       };
       if(!scale(5,6,6)||!scale(3,2,4)||!scale(3,3,3))continue;
       ++res;
       for(int h=0;h<9;h++)cout<<int(key>>(6*(8-h))&63)-30<<' ';
       for(int t:d)cout<<t<<' ';
       cout<<c<<'\n';
    }
 }
 cerr<<"Positions "<<n<<", unordered pairs "<<a.size()<<", midpoints "<<index.size()
     <<", at least 23 pairs "<<big<<", D shells "<<tested<<", four shells "<<res<<endl;
}
