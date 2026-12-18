#include <bits/stdc++.h>
using namespace std;
using Z=long long;
int P=1009;
int inv[11000];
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


 bool exclude(){
   assert(q==7);
   int z[9][2]={}; z[8][0]=1;
   for(int i=7;i>=0;i--){
      if(!data[i][i])z[i][1]=1;
      else for(int k=0;k<2;k++){
         int r=0;for(int j=i+1;j<9;j++)r+=data[i][j]*z[j][k];z[i][k]=mod(-r);
      }
   }
   int poly[3][3]{};
   for(int i=0;i<3;i++){
       int a=i==1?3:0,b=i?3:0,t=i==2?6:7;
       for(int j=0;j<2;j++)for(int k=0;k<2;k++){
          int n=-z[t][j]*z[8][k];for(int l=0;l<3;l++)n+=z[a+l][j]*z[b+l][k];
          poly[i][j+k]=mod(poly[i][j+k]+n);
       }
   }
   for(int i=0;i<3;i++)for(int j=0;j<i;j++)
     for(int k=0;k<3;k++)for(int h=0;h<k;h++)if((poly[i][k]*poly[j][h]-poly[i][h]*poly[j][k])%P!=0)return true;
   return false;
 }
};
struct Data {
 int n,id,col[7][48],target[7][3];
 int symN=0,perm[61][48];
};
struct Test{
 Data &p;
 int base[7];int M[7][51],N[7];
 int count[11]{};
 bool printall;
 void test(int x,int y){
   int ids[9];copy(base,base+7,ids);
   ids[7]=x;ids[8]=y;
   sort(ids,ids+9);
   for(int k=0;k<p.symN;k++){
     int imgs[9];int lo=p.n;
     for(int i=0;i<9;i++)lo=min(lo,imgs[i]=p.perm[k][ids[i]]);
     if(lo<ids[0])return;
     if(lo==ids[0]){
       sort(imgs,imgs+9);
       if(lexicographical_compare(imgs,imgs+9,ids,ids+9))return;
     }
   }
   Sys sys{};bool bad=false;int fixed=-1;
   for(int i=0;i<7;i++){
       if(M[i][x]==0&&M[i][y]==0){
          if(fixed!=-1&&fixed!=N[i]){count[10]++;return;}
          fixed=N[i];
       }
       V a={M[i][p.n],M[i][p.n+1],M[i][p.n+2],mod(-M[i][x]),mod(-M[i][y])};
       auto r=dot(a,a);r[7]=mod(r[7]-1);
       if(!sys.push(r))bad=true;
   }
   if(bad){count[8]++;return;}
   if(sys.q==7&&sys.exclude()){count[9]++;return;}
   ++count[sys.q];
   if(printall){
      cout<<p.id<<" "<<sys.q;for(int i:ids)cout<<" "<<i;
      cout<<"\n";
   }
 }
 void solve(){
   for(int i=0;i<7;i++){
      copy(p.col[i],p.col[i]+p.n,M[i]);copy(p.target[i],p.target[i]+3,M[i]+p.n);
   }
   for(int i=0;i<7;i++){
       int j=i;while(j<7&&!M[j][base[i]])j++;
       if(j==7)return;
       if(j!=i)swap(M[i],M[j]);
       int w=inv[M[i][base[i]]];
       for(int k=0;k<p.n+3;k++)M[i][k]=M[i][k]*w%P;
       for(int j=0;j<7;j++)if(j!=i&&M[j][base[i]]){
          int t=P-M[j][base[i]];
          for(int k=0;k<p.n+3;k++)M[j][k]=(M[j][k]+t*M[i][k])%P;
       }
   }
   for(int i=0;i<7;i++){
       int x=0;for(int j=p.n;j<p.n+3;j++)x+=M[i][j]*M[i][j];N[i]=x%P;
   }
   int avail[48],len=0;
   for(int k=0;k<p.n;k++){
       bool ok=true;
       for(int i=6;i>=0&&base[i]>k;i--)if(M[i][k])ok=false;
       if(ok)avail[len++]=k;
   }
   for(int i=0;i<len;i++)for(int j=0;j<=i;j++)test(avail[i],avail[j]);
 }
 void choose(int k,int start){
   if(k==7){solve();return;}
   for(int j=start;j<=p.n+k-7;j++){base[k]=j;choose(k+1,j+1);}
 }
};
int main(int argc,char**argv){
 P=atoi(argv[argc-1]);assert(P>10&&P<11000);
 int phi=0;while(phi<P&&mod(phi*phi-phi-1))phi++;assert(phi<P);
 inv[1]=1;for(int i=2;i<P;i++)inv[i]=P-P/i*inv[P%i]%P;
 Data p;
 while(cin>>p.id>>p.n>>p.symN){
   for(int t=0;t<p.symN;t++)for(int i=0;i<p.n;i++)cin>>p.perm[t][i];
   for(int i=0;i<p.n;i++)for(int j=0;j<7;j++){
       int x;cin>>x;p.col[j][i]=mod(x);
   }
   for(auto &a:p.target){
     int b[6];for(int &v:b)cin>>v;
     for(int j=0;j<3;j++)a[j]=mod(b[j]+phi*b[j+3]);
   }
   assert(cin);
   Test s{p};s.printall=argc>1;s.choose(0,0);
   cerr<<p.id<<" "<<p.n<<" "<<p.symN<<" | ";for(int v:s.count)cerr<<v<<" ";cerr<<endl;
 }
}
