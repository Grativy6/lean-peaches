#include<bits/stdc++.h>
using namespace std;
using V=array<int,6>;
using Row=array<int,13>;
int P=1009;
int phi=0,inv[11000],L;
int mod(int x){return (x%P+P)%P;}
Row dot(V a,V b){
 Row e{};
 int h=9;
 for(int j=0;j<3;j++){
    e[12]=mod(e[12]+a[j]*b[j]+mod(a[j+3]*b[j+3])*L);
    for(int k=0;k<3;k++)e[3*j+k]=mod(a[j+3]*b[k]+b[j+3]*a[k]);
    for(int k=0;k<j;k++)e[h++]=mod(a[3+j]*b[3+k]+b[3+j]*a[3+k]);
 }
 return e;
}
Row want(V a,V b,int w){
 auto e=dot(a,b);e[12]=mod(e[12]-w);return e;
}
struct Lin{
 int q=0,piv[12];Row C[12];
 bool push(Row v){
   for(int i=0;i<q;i++){
      int r=P-v[piv[i]];
      if(r!=P)for(int j=0;j<13;j++)v[j]=(v[j]+r*C[i][j])%P;
   }
   for(int h=0;h<13;h++)if(v[h]){
      if(q==11||h==12)return false;
      piv[q]=h;
      for(int j=0;j<13;j++)C[q][j]=v[j]*inv[v[h]]%P;
      ++q;return true;
   }
   return true;
 }
 bool possible()const{
  if(q<11)return true;
  int z[13][2]{},used=0,m=0;
  for(int i=0;i<q;i++)used|=1<<piv[i];
  for(int i=0;i<13;i++)if(!(used>>i&1))z[i][m++]=1;
  for(int i=q-1;i>=0;i--)for(int t=0;t<2;t++){
     int s=0;
     for(int j=0;j<13;j++)s+=C[i][j]*z[j][t];
     z[piv[i]][t]=mod(-s);
  }
  int vec[3]{},p=-1,idx=9;
  for(int i=0;i<3;i++)for(int j=0;j<=i;j++){
    int r[3]{};
    for(int x=0;x<2;x++)for(int y=0;y<2;y++){
        int v=0;for(int t=0;t<3;t++)v+=z[3*i+t][x]*z[3*j+t][y];
        v-=(i==j?L*z[12][x]%P:z[idx][x])*z[12][y];
        r[x+y]=mod(r[x+y]+v);
    }
    if(i!=j)idx++;
    if(p<0){
      for(int l=0;l<3;l++)if(r[l]){p=l;copy(r,r+3,vec);break;}
    }else for(int l=0;l<3;l++)if(mod(vec[l]*r[p]-r[l]*vec[p]))return false;
  }
  return true;
 }

 bool useful()const{
   if(q<10)return true;
   if(q==11)return possible();
   int z[13][3]{},used=0,m=0;
   for(int i=0;i<q;i++)used|=1<<piv[i];
   for(int j=0;j<13;j++)if(!(used>>j&1))z[j][m++]=1;
   for(int i=q-1;i>=0;i--)for(int t=0;t<3;t++){
      int s=0;for(int j=0;j<13;j++)s+=C[i][j]*z[j][t];
      z[piv[i]][t]=mod(-s);
   }
   int mat[6][6]{},rank=0,idx=9;
   for(int i=0;i<3;i++)for(int j=0;j<=i;j++){
      int row[6]{},w=0;
      for(int t=0;t<3;t++)for(int u=0;u<=t;u++){
         int v=0;for(int k=0;k<3;k++)v+=z[3*i+k][t]*z[3*j+k][u];
         v-=(i==j?L*z[12][t]%P:z[idx][t])*z[12][u];
         if(u!=t){
             for(int k=0;k<3;k++)v+=z[3*i+k][u]*z[3*j+k][t];
             v-=(i==j?L*z[12][u]%P:z[idx][u])*z[12][t];
         }
         row[w++]=mod(v);
      }
      if(i!=j)idx++;
      for(int h=0;h<6;h++)if(row[h]){
         if(!mat[h][h]){
             int a=inv[row[h]];for(int k=h;k<6;k++)mat[h][k]=a*row[k]%P;
             if(++rank>4)return false;
             break;
         }
         int v=P-row[h];for(int k=h;k<6;k++)row[k]=(row[k]+v*mat[h][k])%P;
      }
   }
   return true;
 }
};
struct Case{

 struct Perm{int a[9],mask;};
 vector<Perm> perms;
 bool keep(int i,int j,int k,int s)const{
    auto key=[](int i,int j,int k,int s)->long long{
       if((i&-i)>(j&-j))swap(i,j);
       if((i&-i)>(k&-k))swap(i,k);
       if((j&-j)>(k&-k))swap(j,k);
       if((i&-i)&s)s^=i;
       if((j&-j)&s)s^=j;
       if((k&-k)&s)s^=k;
       return (((i*512ll+j)*512ll+k)*512ll+s);
    };
    auto prior=key(i,j,k,s);
    for(auto &p:perms){
       int a=0,b=0,c=0;
       for(int t=0;t<9;t++){
          a|=((i>>p.a[t])&1)<<t;
          b|=((j>>p.a[t])&1)<<t;
          c|=((s>>p.a[t])&1)<<t;
       }
       if(key(a,b,511-a-b,c^p.mask)<prior)return false;
    }
    return true;
 }

 int num=0,id,parts[3]{};
 V A[9],all[256];Lin start;
 int small,oc,cub,ico;
 int stats[6]{};
 vector<array<int,4>> results;
 V group(int mask,int signs){
   V v{};
   for(int i=0;i<9;i++)if(mask>>i&1)for(int j=0;j<6;j++)v[j]=mod(v[j]+(signs>>i&1?-1:1)*A[i][j]);
   return v;
 }
 bool load(istream &f){
    if(!(f>>id))return false;
    for(auto& a:A){
        int r[9];for(int& u:r)f>>u;assert(f);
        for(int j=0;j<3;j++)a[j]=mod(r[j]+phi*r[j+3]),a[3+j]=mod(r[j+6]*inv[2]);
        assert(start.push(want(a,a,L)));
    }
    int n;f>>n;perms.resize(n);
    for(auto &t:perms){for(auto& v:t.a)f>>v;f>>t.mask;}
    assert(f);
    for(int mask=0;mask<256;mask++)all[mask]=group(511,mask);
    small=mod(2*(2-phi));oc=mod(4*small);cub=mod(6*small);ico=mod(4*(3-phi));
    return true;
 }
 bool more(Lin &s,int val,int n){
    for(int v=0;v<256;v++){
       Lin r=s;
       if(r.push(want(all[v],all[v],val))&&r.useful()&&!--n)return true;
    }
    return false;
 }
 bool scan(Lin &s){
    vector<int> cand;
    for(int v=0;v<256;v++){
       Lin r=s;
       if(r.push(want(all[v],all[v],oc))&&r.useful())cand.push_back(v);
    }
    for(int i=0;i<cand.size();i++){
       V a=all[cand[i]]; Lin x=s; x.push(want(a,a,oc));
       for(int j=0;j<i;j++){
           V b=all[cand[j]];Lin y=x;
           if(!y.push(want(b,b,oc))||!y.push(dot(a,b))||!y.useful())continue;
           for(int k=0;k<j;k++){
              V c=all[cand[k]];Lin z=y;
              if(z.push(want(c,c,oc))&&z.push(dot(a,c))&&z.push(dot(b,c))&&z.useful()&&more(z,cub,4))return true;
           }
       }
    }
    return false;
 }
 void run(){
   for(int i=1;i<511;i+=2){
    int u=511^i,l=u&-u;
    if(__builtin_popcount(i)<2)continue;
    for(int j=u;j;j=(j-1)&u)if((j&l)&&__builtin_popcount(j)>=2&&__builtin_popcount(u-j)>=2){
        int k=u-j;
        int signs=511^((i&-i)|l|(k&-k));
        for(int mask=signs;;mask=(mask-1)&signs){
           V a=group(i,mask),b=group(j,mask),c=group(k,mask);
           Lin s=start;stats[0]++;
           if(s.push(want(a,a,small))&&s.push(want(b,b,small))&&s.push(want(c,c,small))&&
              s.push(dot(a,b))&&s.push(dot(a,c))&&s.push(dot(b,c))&&s.useful()){
               if(!keep(i,j,k,mask))continue;
               stats[1]++;
               if(scan(s)){results.push_back({i,j,k,mask});stats[2]++;}
           }
           if(!mask)break;
        }
    }
   }
 }
};
int main(int argc,char**argv){
 assert(argc==2);P=atoi(argv[1]);assert(P>10&&P<11000);
 while(phi<P&&mod(phi*phi-phi-1))phi++;assert(phi<P);
 inv[1]=1;for(int i=2;i<P;i++)inv[i]=P-P/i*inv[P%i]%P;
 L=mod(phi+2);
 Case c;
 while(true){
   Case s{};if(!s.load(cin))break;
   s.run();
   for(auto a:s.results){cout<<s.id;for(auto v:a)cout<<" "<<v;cout<<'\n';}cout.flush();
   cerr<<s.id<<" "<<s.start.q<<" "<<s.stats[0]<<" "<<s.stats[1]<<" "<<s.stats[2]<<endl;
 }
}
