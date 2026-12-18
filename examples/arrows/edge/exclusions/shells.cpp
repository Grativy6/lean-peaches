// Given a basis of eight sign columns of the dodecahedron, test for
// the right two shells and then the pairwise inner products. Exact filter.
#include <bits/stdc++.h>
using namespace std;
constexpr int P=1009,M=80;
int inv[P],pass[P],phi;
int mod(int x){return (x%P+P)%P;}
struct Data {int id,n,a[8][M],d[8];};
using Arrow=array<int,3>;
using Value=array<int,6>;
bool clique(const vector<int>& adj,int k,int mask) {
  if(k==0)return true;
  while(__builtin_popcount((unsigned)mask)>=k){
    int i=__builtin_ctz((unsigned)mask);
    mask&=mask-1;
    if(clique(adj,k-1,mask&adj[i]))return true;
  }
  return false;
}
struct System8{
 const Data &p;
 int id[8];
 struct mat{int a[8][M],det;};
 mat ms[7];
 long long test=0,all=0,shell=0,win=0,rank8=0;
 vector<array<int,8>> hits;
 explicit System8(const Data& a):p(a){}
 bool screen(){
    int a[8][11];
    for(int i=0;i<8;i++){
        for(int j=0;j<8;j++)a[i][j]=p.a[i][id[j]];
        for(int j=0;j<3;j++)a[i][8+j]=p.a[i][p.n+j];
    }
    for(int i=0;i<8;i++){
        int k=i;while(k<8&&!a[k][i])k++;
        assert(k<8);
        swap(a[i],a[k]);int v=inv[a[i][i]];
        for(int j=i+1;j<11;j++)a[i][j]=(a[i][j]*v)%P;
        for(int k=i+1;k<8;k++){
            int w=P-a[k][i];
            for(int j=i+1;j<11;j++)a[k][j]=(a[k][j]+w*a[i][j])%P;
        }
    }
    Arrow v{};
    for(int i=7;i>=0;i--){
        for(int j=0;j<3;j++){
            int sum=a[i][8+j];
            for(int l=i+1;l<8;l++)sum+=(P-a[i][l])*a[l][8+j];
            a[i][8+j]=sum%P;v[j]+=sum%P;
        }
    }
    const int cube=mod(6-3*phi),ico=mod(3-phi);
    Arrow vertices[2][128];int counts[2]={};
    for(int j=0;j<128;j++){
       if(j){
           int i=__builtin_ctz((unsigned)j),q=1-((j>>i)&2);
           for(int z=0;z<3;z++)v[z]-=2*q*a[i][8+z];
       }
       int r=(v[0]*v[0]+v[1]*v[1]+v[2]*v[2])%P;
       if(r==cube)vertices[0][counts[0]++]=v;
       if(r==ico)vertices[1][counts[1]++]=v;
    }
    if(counts[0]<4||counts[1]<6)return false;
    ++shell;
    for(int y=0;y<2;y++){
        int n=counts[y];
        if(n>30)continue;
        vector<int> g(n,0);
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            auto u=vertices[y][i],t=vertices[y][j];
            int d=mod(u[0]*t[0]+u[1]*t[1]+u[2]*t[2]);
            int b=mod(y?(2*phi-1)*d:3*d),c=y?ico:cube;
            if(b==c||mod(b+c)==0){g[i]|=1<<j;g[j]|=1<<i;}
        }
        if(!clique(g,y?6:4,(1<<n)-1))return false;
    }
    return true;
 }
 void step(int d,int b){
    auto& A=ms[d];
    if(d==6){
        for(int i=b;i<p.n-1;i++){
            int u=A.a[6][i]*A.det%P,v=A.a[7][i]*A.det%P;
            for(int j=i+1;j<p.n;j++){
                int delta=mod(u*A.a[7][j]-v*A.a[6][j]);
                if(delta)rank8++;
                if(!pass[delta])continue;
                all++;id[6]=i;id[7]=j;
                if(screen()){win++;array<int,8> q;copy(id,id+8,q.begin());hits.push_back(q);}
            }
        }
        return;
    }
    auto& B=ms[d+1];
    for(int i=b;i<=p.n+d-8;i++){
        int r=d;while(r<8&&!A.a[r][i])r++;
        if(r==8)continue;
        id[d]=i;
        int w=inv[A.a[r][i]];B.det=mod(A.det*(r==d?1:-1)*A.a[r][i]);
        for(int k=d+1;k<8;k++){
           int l=k==r?d:k;int q=P-A.a[l][i]*w%P;
           for(int j=i+1;j<p.n;j++)B.a[k][j]=(A.a[l][j]+q*A.a[r][j])%P;
        }
        step(d+1,i+1);
    }
 }
 void go(int x,int y){
    for(int i=0;i<8;i++)for(int j=0;j<p.n;j++)ms[0].a[i][j]=p.a[i][j];
    ms[0].det=1;
    for(int d=0;d<2;d++){
     auto& A=ms[d];auto& B=ms[d+1];
     int i=d?y:x;id[d]=i;
     int r=d;while(r<8&&!A.a[r][i])r++;if(r==8)return;
     int w=inv[A.a[r][i]];B.det=mod(A.det*(r==d?1:-1)*A.a[r][i]);
     for(int k=d+1;k<8;k++){
       int l=k==r?d:k;int q=P-A.a[l][i]*w%P;
       for(int j=i+1;j<p.n;j++)B.a[k][j]=(A.a[l][j]+q*A.a[r][j])%P;
     }
    }
    step(2,y+1);
 }
};
int main(){
 inv[1]=1;for(int i=2;i<P;i++)inv[i]=P-P/i*inv[P%i]%P;
 for(int i=1;i<P;i++)assert(i*inv[i]%P==1);
 while(phi<P&&mod(phi*phi-phi-1))phi++;
 assert(phi<P);
 for(int i=-32;i<=32;i+=4)if(i)pass[mod(128*i)]=1;
 Data p;
 while(cin>>p.id>>p.n){
  assert(p.n+3<=M);
  for(int j=0;j<p.n;j++)for(int i=0;i<8;i++){int v;cin>>v;p.a[i][j]=mod(v);}
  for(int i=0;i<8;i++){
    int q[6];for(int&x:q)cin>>x;
    for(int j=0;j<3;j++)p.a[i][p.n+j]=mod(q[j]+phi*q[j+3]);
  }
  assert(cin);
  vector<pair<int,int>> jobs;
  for(int y=1;y<=p.n-7;y++)for(int x=0;x<y;x++)jobs.emplace_back(x,y);
  long long r=0,a=0,b=0,c=0;
  #pragma omp parallel for schedule(dynamic) reduction(+:r,a,b,c)
  for(auto job:jobs){
    System8 s(p);s.go(job.first,job.second);
    r+=s.rank8;a+=s.all;b+=s.shell;c+=s.win;
    if(s.win){
      ostringstream q;for(auto& hit:s.hits){q<<p.id;for(auto i:hit)q<<" "<<i;q<<"\n";}
      #pragma omp critical
      cout<<q.str();
    }
  }
  cout.flush();cerr<<p.id<<" "<<p.n<<" "<<r<<" "<<a<<" "<<b<<" "<<c<<endl;
 }
}
