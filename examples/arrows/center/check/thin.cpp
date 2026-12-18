#include<bits/stdc++.h>
using namespace std;
using Z=long long;
int P=10009,phi=0,root=0;
int inv[11000];
int mod(int a){return (a%P+P)%P;}
using Row=array<int,5>;
using V=array<int,4>;
Row inner(V a,V b){
 Row r{};
 for(int i=0;i<3;i++){
   r[i]=(a[3]*b[i]+a[i]*b[3])%P;r[4]+=a[i]*b[i];
 }
 r[4]%=P;r[3]=a[3]*b[3]%P;
 return r;
}
Row sub(Row a,Row b){for(int i=0;i<5;i++)a[i]=mod(a[i]-b[i]);return a;}
struct Sys {
 Row m[4]{};
 int q=0;
 bool insert(Row v){
   for(int i=0;i<4;i++)if(v[i]){
     if(!m[i][i]){
        int w=inv[v[i]];for(int j=i;j<5;j++)m[i][j]=w*v[j]%P;
        ++q;return true;
     }
     int w=P-v[i];
     for(int j=i;j<5;j++)v[j]=(v[j]+w*m[i][j])%P;
   }
   return !v[4];
 }
 bool possible() const {
   if(q<4)return true;
   int t[5]={0,0,0,0,1};
   for(int i=3;i>=0;i--){
     int n=0;for(int j=i+1;j<5;j++)n+=m[i][j]*t[j];
     t[i]=mod(-n);
   }
   return (t[0]*t[0]+t[1]*t[1]+t[2]*t[2])%P==t[3];
 }
};
struct Test {
 int kind,n,bits,id;
 V v[8]{},pts[128]{};
 Row len[128]{},edge[8]{};
 int num=0;
 bool read(istream& in){
    if(!(in>>kind>>n>>bits))return false;
    for(int i=0;i<n;i++){
        int x[7];for(int& a:x)in>>a;
        for(int j=0;j<3;j++)v[i][j]=mod(x[j]+phi*x[j+3]);
        v[i][3]=mod(x[6]);
        edge[i]=inner(v[i],v[i]);
    }
    assert(in);
    return true;
 }
 void fill(int off){
    int f=(1<<n)-1-off;
    assert(f>0);int hi=1<<(31-__builtin_clz(f));
    for(int mask=f^hi;;mask=(mask-1)&(f^hi)){
       V a{};
       for(int j=0;j<n;j++)if(f>>j&1)
          for(int b=0;b<4;b++)a[b]+=((mask>>j&1)?1:-1)*v[j][b];
       for(auto& x:a)x=mod(x);
       pts[num]=a;len[num++]=inner(a,a);
       if(!mask)break;
    }
 }
 // Necessary: one line in the icosahedron has at least five distinct partners.
 bool grow(const Sys&core,const vector<int>&chosen,const vector<int>&avail){
    if(chosen.size()==6)return true;
    for(int v=0;v+6<=int(avail.size()+chosen.size());v++){
       int b=avail[v];
       Sys s=core;
       int x=chosen[0];
       if(!s.insert(sub(len[x],len[b])))continue;
       vector<Sys> left={s};
       for(int a:chosen){
          Row r=inner(pts[a],pts[b]);
          vector<Sys> next;
          for(int eps:{1,-1}){
             Row z;
             for(int h=0;h<5;h++)z[h]=mod(len[x][h]+eps*root*r[h]);
             for(auto ss:left)if(ss.insert(z)&&ss.possible())next.push_back(ss);
          }
          left.swap(next);
          if(left.empty())break;
       }
       vector<int> later(avail.begin()+v+1,avail.end());
       auto used=chosen;used.push_back(b);
       for(auto &step:left)if(grow(step,used,later))return true;
    }
    return false;
 }
 bool ico(const Sys&core){
    for(int a=0;a<num-5;a++){
      vector<int> compatible;
      for(int b=a+1;b<num;b++){
         Sys s=core;
         if(!s.insert(sub(len[a],len[b])))continue;
         auto h=inner(pts[a],pts[b]);
         Row u,w;
         for(int j=0;j<5;j++){
            u[j]=mod(len[a][j]-root*h[j]);w[j]=mod(len[a][j]+root*h[j]);
         }
         Sys copy=s;
         if((s.insert(u)&&s.possible())||(copy.insert(w)&&copy.possible()))compatible.push_back(b);
      }
      if(compatible.size()>=5&&grow(core,{a},compatible))return true;
    }
    return false;
 }
 bool runOne(int off,const Sys& base){
    num=0;fill(0);if(off)fill(off);
    for(int i=0;i<num;i++)for(int j=0;j<i;j++){
      Sys F=base;
      if(!F.insert(sub(len[i],len[j]))||!F.insert(inner(pts[i],pts[j]))||!F.possible())continue;
      for(int k=0;k<j;k++){
         Sys H=F;
         if(H.insert(sub(len[i],len[k]))&&H.insert(inner(pts[i],pts[k]))&&H.insert(inner(pts[j],pts[k]))&&H.possible()&&ico(H)){
           return true;
         }
      }
    }
    return false;
 }
 bool run(){
    for(int waived=kind==0?-1:0;waived<(kind==0?0:n);waived++){
      Sys base;
      if(kind==2)for(int i=0;i<4;i++){base.q++;base.m[i][i]=1;}
      bool good=true;int first=(waived==0);
      for(int i=0;i<n;i++)if(i!=first&&i!=waived&&!base.insert(sub(edge[i],edge[first]))){good=false;break;}
      if(!good||!base.possible())continue;
      if(bits<0){
        for(int mask=1;mask<(1<<n)-1;mask++){
           // For seven active chairs and a single reversed seat,
           // the omitted set has a signed sum of length twice the common length.
           // Drop that extra constraint. This only enlarges the test.
           if(runOne(mask,base))return true;
        }
      }else if(runOne(bits,base))return true;
      if(kind==2)break;
    }
    return false;
 }
};
int main(int argc,char**argv){
 assert(argc==2);P=atoi(argv[1]);assert(P>4&&P<11000);
 while(phi<P&&mod(phi*phi-phi-1))phi++;
 assert(phi<P);root=mod(2*phi-1);
 inv[1]=1;for(int i=2;i<P;++i)inv[i]=P-P/i*inv[P%i]%P;
 int n=0;Test t;
 while(t.read(cin)){
    if(t.run())cout<<n<<" "<<t.kind<<" "<<t.bits<<'\n';
    n++;
 }
 cerr<<n<<'\n';
}
