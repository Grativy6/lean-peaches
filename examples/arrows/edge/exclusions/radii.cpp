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
struct Lin {
 Row r[7];int pivot[7],n=0;
 bool push(Row v) {
    for(int k=0;k<n;k++){
      int w=P-v[pivot[k]];
      if(w==P)continue;
      for(int j=0;j<9;j++)v[j]=(v[j]+w*r[k][j])%P;
    }
    for(int i=0;i<9;i++)if(v[i]){
       if(i==8||n==7)return false;
       int a=inv[v[i]];for(int j=0;j<9;j++)r[n][j]=v[j]*a%P;
       pivot[n++]=i;return true;
    }
    return true;
 }
 bool restrict7() const{
   if(n!=7)return true;
   int z[9][2]{},m=0,used=0;
   for(int i=0;i<n;i++)used|=1<<pivot[i];
   for(int j=0;j<9;j++)if(!(used>>j&1))z[j][m++]=1;
   for(int j=n-1;j>=0;j--)for(int a=0;a<m;a++){
      int s=0;for(int i=0;i<9;i++)s+=r[j][i]*z[i][a];
      z[pivot[j]][a]=mod(-s);
   }
   int b[3][3]{};
   for(int c=0;c<3;c++)for(int i=0;i<2;i++)for(int j=0;j<2;j++){
       int t=c==2?6:7,u=c==1?3:0,v=c?3:0;
       int y=-z[t][i]*z[8][j];
       for(int a=0;a<3;a++)y+=z[u+a][i]*z[v+a][j];
       b[c][i+j]=mod(b[c][i+j]+y);
   }
   for(int i=0;i<3;i++)for(int j=0;j<i;j++)
    for(int k=0;k<3;k++)for(int h=0;h<k;h++)
      if((b[i][k]*b[j][h]-b[i][h]*b[j][k])%P!=0)return false;
   return true;
 }
};
struct Data {
 int n,id,col[7][48],target[7][3];
 int symN=0,perm[61][48];
};

struct Analyze{
 V a[9],p[256];
 Row nr[256];
 int phi,cube,ico,octa,ta;
 int width=256;
 struct Kind {
  int norm,edge,count;bool equi;
 };
 Kind tet,oct,icoK,cub;
 void init(int t){
    phi=t;cube=mod(6-3*phi);ico=mod(3-phi);octa=mod(4-2*phi);ta=cube*inv[2]%P;
    tet={ta,ta*inv[3]%P,4,true};oct={octa,0,3,false};
    icoK={ico,phi-1,6,false};cub={cube,mod(2-phi),4,true};
    for(int i=0;i<width;i++){
      V b{};for(int k=0;k<9;k++)for(int j=0;j<5;j++)b[j]+=a[k][j]*(1-2*((i>>k)&1));
      for(int& x:b)x=mod(x);p[i]=b;
      nr[i]=dot(b,b);
    }
 }
 bool enough(Lin &s,Kind K,int* indices,int n){
    int count=0;
    for(int i=0;i<n;i++){
       Row r=nr[indices[i]];r[8]=mod(r[8]-K.norm);
       Lin c=s;
       if(c.push(r)&&c.restrict7()&&++count>=K.count)return true;
    }
    return false;
 }
 bool cluster(Lin core,Kind f,int*idx,int n,int*used,int num,int round) {
    if(num==f.count){
       if(round==3)return true;
       V sp{};
       if(f.count==4){ /* Four points of a true tetrahedron share a signed dependency. */ }
       return section(core,round+1);
    }
    for(int j=0;j<=n+num-f.count;j++){
       int v=idx[j];Row r=nr[v];r[8]=mod(r[8]-f.norm);Lin s=core;
       if(!s.push(r)||!s.restrict7())continue;
       Lin now[64];now[0]=s;int total=1;
       for(int i=0;i<num;i++){
           int h=0;
           Row r=dot(p[v],p[used[i]]);
           for(int b:{-1,1}){
             auto rr=r;rr[8]=mod(rr[8]+b*f.edge);
             for(int t=0;t<total;t++){
                 Lin local=now[t];
                 if(local.push(rr)&&local.restrict7())now[32+h++]=local;
             }
           }
           if(h==0){total=0;break;}
           total=h;copy(now+32,now+32+total,now);
       }
       used[num]=v;
       for(int h=0;h<total;h++)if(cluster(now[h],f,idx+j+1,n-j-1,used,num+1,round))return true;
    }
    return false;
 }
 bool section(Lin core,int round){
    Kind f=round==1?tet:round==2?cub:icoK;
    int idx[256],m=0,used[8];
    for(int i=0;i<256;i++){
       Lin t=core;Row r=nr[i];r[8]=mod(r[8]-f.norm);
       if(t.push(r)&&t.restrict7())idx[m++]=i;
    }
    return m>=f.count&&cluster(core,f,idx,m,used,0,round);
 }
 int screen(Lin&base,int* valid,int n,int mode){
    // Necessary conditions for an octahedron and four other radii.
    int order[256],w=0;
    for(int i=0;i<n;i++){
       int j=valid[i];Row r=nr[j];r[8]=mod(r[8]-octa);Lin s=base;
       if(!s.push(r)||!s.restrict7())continue;
       order[w++]=j;
    }
    if(w<3)return 0;
    if(mode<1)return w;
    for(int i=2;i<w;i++){
        Lin s=base;Row r=nr[order[i]];r[8]=mod(r[8]-octa);s.push(r);
        for(int j=1;j<i;j++){
            Lin c=s;r=nr[order[j]];r[8]=mod(r[8]-octa);
            if(!c.push(r)||!c.push(dot(p[order[i]],p[order[j]]))||!c.restrict7())continue;
            for(int k=0;k<j;k++){
                Lin z=c;r=nr[order[k]];r[8]=mod(r[8]-octa);
                if(z.push(r)&&z.push(dot(p[order[i]],p[order[k]]))&&z.push(dot(p[order[j]],p[order[k]]))&&z.restrict7()){
                   if(section(z,1))return w;
                }
            }
        }
    }
    return 0;
 }
};
int main(int argc,char**argv){
 P=atoi(argv[argc-1]);assert(P>10&&P<11000);
 int phi=0;while(phi<P&&mod(phi*phi-phi-1))phi++;assert(phi<P);
 inv[1]=1;for(int i=2;i<P;i++)inv[i]=P-P/i*inv[P%i]%P;
 Data db[6]{};
 ifstream infile(argv[1]);int qi;
 while(infile>>qi){
   Data &p=db[qi];infile>>p.n>>p.symN;
   for(int t=0;t<p.symN;t++)for(int i=0;i<p.n;i++)infile>>p.perm[t][i];
   for(int i=0;i<p.n;i++)for(int j=0;j<7;j++){
       int x;infile>>x;p.col[j][i]=mod(x);
   }
   for(auto &a:p.target){
     int b[6];for(int &v:b)infile>>v;
     for(int j=0;j<3;j++)a[j]=mod(b[j]+phi*b[j+3]);
   }
 }
 int id,q;int counts[8]{},tot[8]{};
 int mode=atoi(argv[2]),qmin=atoi(argv[3]),qmax=atoi(argv[4]);
 vector<array<int,11>> work;
 while(cin>>id>>q){
    array<int,11> e;e[0]=id;e[1]=q;
    for(int j=2;j<11;j++)cin>>e[j];
    assert(cin);
    if(q>=qmin&&q<=qmax){work.push_back(e);tot[q]++;}
 }
 #pragma omp parallel for schedule(dynamic,50) reduction(+:counts)
 for(auto e:work){
    int id=e[0],q=e[1];
    int *w=e.data()+2;
    int mat[7][12];
    auto &p=db[id];
    for(int i=0;i<7;i++){
       for(int j=0;j<9;j++)mat[i][j]=p.col[i][w[j]];
       for(int j=0;j<3;j++)mat[i][9+j]=p.target[i][j];
    }
    int order[9];iota(order,order+9,0);
    for(int i=0;i<7;i++){
       int j=i,k=7;
       for(;j<9;j++){
          k=i;while(k<7&&!mat[k][j])k++;
          if(k<7)break;
       }
       assert(j<9);swap(order[i],order[j]);for(auto &r:mat)swap(r[i],r[j]);
       swap(mat[i],mat[k]);int d=inv[mat[i][i]];
       for(int j=i;j<12;j++)mat[i][j]=d*mat[i][j]%P;
       for(int r=0;r<7;r++)if(r!=i&&mat[r][i]){
         int z=P-mat[r][i];
         for(int j=i;j<12;j++)mat[r][j]=(mat[r][j]+z*mat[i][j])%P;
       }
    }
    Analyze prob;
    V *a=prob.a; for(int j=0;j<9;j++)a[j]=V{};
    for(int i=0;i<7;i++)a[i]={mat[i][9],mat[i][10],mat[i][11],mod(-mat[i][7]),mod(-mat[i][8])};
    a[7][3]=a[8][4]=1;
    Lin s{};for(int k=0;k<7;k++){Row r=dot(a[k],a[k]);r[7]=mod(r[7]-1);assert(s.push(r));}
    assert(s.n==q);
    prob.init(phi);
    int valid[256];iota(valid,valid+256,0);
    int r=prob.screen(s,valid,256,mode);
    if(r){
       counts[q]++;
       #pragma omp critical
       {for(int k=0;k<11;k++)cout<<e[k]<<' ';cout<<'\n';}
    }
 }
 for(int i=0;i<8;i++)cerr<<i<<" "<<tot[i]<<" "<<counts[i]<<endl;
}
