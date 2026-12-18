#include <bits/stdc++.h>
using namespace std;
using Z=long long;
int P=1009;
int inv[12000];
int mod(int x){return (x%P+P)%P;}
using Row = array<int,9>;
using V = array<int,5>;
Row dot(V a,V b){
 Row r{};
 for(int i=0;i<3;i++){
   r[i]=(a[3]*b[i]+a[i]*b[3])%P;r[i+3]=(a[4]*b[i]+a[i]*b[4])%P;
   r[8]+=a[i]*b[i];
 }
 r[8]%=P;
 r[6]=(a[3]*b[4]+a[4]*b[3])%P;
 r[7]=(a[3]*b[3]+a[4]*b[4])%P;
 return r;
}
Row sub(Row a,const Row& b){for(int i=0;i<9;i++)a[i]=mod(a[i]-b[i]);return a;}
struct Sys {
  Row data[9]{};
  int q=0;
  bool push(Row r){
   for(int i=0;i<9;i++)if(r[i]){
      if(i==8)return false;
      if(!data[i][i]){
        int w=inv[r[i]];
        for(int j=i;j<=8;j++)r[j]=r[j]*w%P;
        data[i]=r;
        q++;return true;
      }
      int w=P-r[i];
      for(int j=i;j<=8;j++)r[j]=(r[j]+data[i][j]*w)%P;
   }
   return true;
  }

  bool poly() const{
    if(q<6)return true;
    if(q==8)return norm();
    // Solve pivot rows for the free variables and the homogeneous coordinate.
    int z[9][3]={},n=9-q,m=1;
    z[8][0]=1;
    for(int i=7;i>=0;i--){
        if(!data[i][i])z[i][m++]=1;
        else for(int k=0;k<n;k++){
            long long t=0;
            for(int j=i+1;j<9;j++)t+=1LL*data[i][j]*z[j][k];
            z[i][k]=mod(-int(t%P));
        }
    }
    int B[3][6]{},r=0;
    for(int j=0;j<n;j++)for(int k=0;k<=j;k++,r++){
        for(int c=0;c<3;c++){
           int a=c==1?3:0,b=c?3:0,t=c==2?6:7;
           Z x=-1LL*z[t][j]*z[8][k], y=-1LL*z[t][k]*z[8][j];
           for(int h=0;h<3;h++){
             x+=1LL*z[a+h][j]*z[b+h][k];y+=1LL*z[a+h][k]*z[b+h][j];
           }
           B[c][r]=mod((x+(j==k?0:y))%P);
        }
    }
    // Homogeneous degree 3 in two variables, or 4 in three variables.
    int piv[15][15]{},rank=0;
    int size=q==7?4:15;
    auto ind=[](int y,int z){return (y+z)*(y+z+1)/2+z;};
    for(int c=0;c<3;c++)for(int h=0;h<=(n-1);h++)for(int l=0;l<=h;l++){
        if(n==2&&l!=0)continue;
        int v[15]{};
        int j=0;
        for(int w=0;w<=2;w++)for(int b=0;b<=(n==2?0:w);b++){
            // With three variables the order is x²,xy,xz,yy,yz,zz, while
            // col indices in B are x²,xy,yy,xz,yz,zz.
            int term=n==2?j:(j==2?3:j==3?2:j);
            v[n==2?h+w:ind(h-l+w-b,l+b)]=B[c][term];j++;
        }
        for(int u=0;u<size;u++)if(v[u]){
            if(!piv[u][u]){
                for(int w=u;w<size;w++)piv[u][w]=v[w]*inv[v[u]]%P;
                rank++;break;
            }
            int k=P-v[u];for(int w=u;w<size;w++)v[w]=(v[w]+piv[u][w]*k)%P;
        }
        if(rank==size)return false;
    }
    return true;
  }
  bool norm() const {
     if(q<8)return true;
     int z[9]={0,0,0,0,0,0,0,0,1};
     for(int i=7;i>=0;i--){
        int x=0;for(int j=i+1;j<=8;j++)x+=data[i][j]*z[j];
        z[i]=mod(-x);
     }
     int a=0,b=0,c=0;for(int j=0;j<3;j++)a+=z[j]*z[j],b+=z[j+3]*z[j+3],c+=z[j]*z[j+3];
     return mod(a)==z[7]&&mod(b)==z[7]&&mod(c)==z[6];
  }
};

struct Item {int b; Row pos,neg,n;};
bool extend(const Sys &core,const vector<Item> &items,int start,int need,Row* norms,V*v,int root,int a,vector<int>&inside, bool flag) {
 if(!need)return true;
 int end=int(items.size())-need;
 for(int i=start;i<=end;i++){
   auto &u=items[i];Sys r=core;
   if(!r.push(u.n))continue;
   for(Row z:{u.pos,u.neg}){
    Sys s=r;
    if(!s.push(z)||!s.poly())continue;
    vector<Sys> left(1,s);
    for(int j:inside) {
       Row x=dot(v[j],v[u.b]),p,n;
       for(int l=0;l<9;l++)p[l]=mod(norms[a][l]+root*x[l]),n[l]=mod(norms[a][l]-root*x[l]);
       vector<Sys> next;
       for(auto &t:left)for(auto rr:{p,n}){
          Sys sub=t;
          if(sub.push(rr)&&sub.poly())next.push_back(sub);
       }
       left.swap(next);if(left.empty())break;
    }
    inside.push_back(u.b);
    for(auto &step:left)if(extend(step,items,i+1,need-1,norms,v,root,a,inside,flag))return true;
    inside.pop_back();
   }
 }
 return false;
}
bool ico(Sys core,int id,int i,int j,int k,Row *norms,V *v,int phi){
    int root=mod(2*phi-1);
    for(int a=0;a<123;a++){
        vector<Item> items;
        for(int b=a+1;b<128;b++){
            Sys s=core;Row n=sub(norms[a],norms[b]);
            if(!s.push(n))continue;
            Row cross=dot(v[a],v[b]),pos,neg;
            for(int l=0;l<9;l++){
               pos[l]=mod(norms[a][l]+root*cross[l]);neg[l]=mod(norms[a][l]-root*cross[l]);
            }
            Sys s2=s;
            if((s.push(pos)&&s.poly())||(s2.push(neg)&&s2.poly()))items.push_back({b,pos,neg,n});
        }
        if(items.size()<5)continue;
        vector<int> idx;
        if(extend(core,items,0,5,norms,v,root,a,idx,false)){
           cout<<id<<" "<<i<<" "<<j<<" "<<k<<" "<<core.q<<" "<<a;
           for(int b:idx)cout<<" "<<b;
           cout<<endl;
           return true;
        }
    }
    return false;
}
int main(int argc,char**argv){
 assert(argc==2);P=atoi(argv[1]);assert(P>3&&P<11000);
 int phi=0;while(phi<P && mod(phi*phi-phi-1))++phi;
 assert(phi<P);
 inv[1]=1;for(int i=2;i<P;i++)inv[i]=P-P/i*inv[P%i]%P;
 int id;
 while(cin>>id){
  V a[8];
  Sys s{};
  bool failed=false;
  for(auto& x:a){
    int r[8];for(int& v:r)cin>>v;
    for(int i=0;i<3;i++)x[i]=mod(r[i]+phi*r[i+3]);
    x[3]=mod(r[6]);x[4]=mod(r[7]);
    Row z=dot(x,x);z[7]=mod(z[7]-16);
    if(!s.push(z))failed=true;
  }
  if(failed)continue;
  V v[128]{};
  for(int i=0;i<128;i++)for(int k=0;k<8;k++)for(int j=0;j<5;j++)
    v[i][j]=mod(v[i][j]+a[k][j]*(1-2*((i>>k)&1)));
  Row norms[128];for(int i=0;i<128;i++)norms[i]=dot(v[i],v[i]);
  int cnt[10]{};
  for(int i=0;i<128;i++)for(int j=0;j<i;j++){
    Sys pair=s;
    if(!pair.push(sub(norms[i],norms[j]))||!pair.push(dot(v[i],v[j]))||!pair.norm())continue;
    for(int k=0;k<j;k++){
     Sys both=pair;
     if(both.push(sub(norms[i],norms[k]))&&both.push(dot(v[i],v[k]))&&both.push(dot(v[j],v[k]))&&both.poly()){
      cnt[both.q]++;ico(both,id,i,j,k,norms,v,phi);
     }
    }
  }
  if(s.q==0)abort();
 }
}
