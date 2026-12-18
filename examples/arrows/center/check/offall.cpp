#include <bits/stdc++.h>
using namespace std;
using V=array<int,6>;
const int MAX=180;
using Set=bitset<MAX>;
using Triple=array<int,3>;
using Quad=array<int,4>;
struct Case {
 int n,id;V m[8],v[MAX];
 long long key[MAX];
 int deg[MAX];
 vector<Quad> quads;
 vector<Triple> list[MAX];
 bool read(istream& f){
    if(!(f>>id>>n))return false;
    assert(n<MAX/2);
    for(auto &a:m)for(auto& x:a)f>>x;
    for(int i=0;i<n;i++)for(int j=0;j<6;j++){
      f>>v[2*i][j];v[2*i+1][j]=-v[2*i][j];
    }
    return true;
 }
 void cards(){
    unordered_map<long long,int> ids;
    for(int i=0;i<2*n;i++){
       key[i]=0;for(int x:v[i])key[i]=key[i]*256+x;
       ids[key[i]]=i;
    }
    assert(int(ids.size())==2*n);
    for(int a=0;a<2*n;a+=2)for(int b=a+2;b<2*n;b++)for(int c=(b|1)+1;c<2*n;c++){
        auto i=ids.find(-key[a]-key[b]-key[c]);
        if(i!=ids.end()&&i->second>=(c|1)+1){
          quads.push_back({a,b,c,i->second});
        }
    }
    vector<int> order(n);iota(order.begin(),order.end(),0);
    vector<bool> alive(quads.size(),true);
    int pos=0;
    for(int a=0;a<n;a++){
        int deg[MAX]{};
        for(int j=0;j<int(quads.size());j++)if(alive[j])for(int t:quads[j])deg[t/2]++;
        int k=*min_element(order.begin(),order.end(),[&](int i,int j){return deg[i]<deg[j];});
        order.erase(find(order.begin(),order.end(),k));
        this->deg[k]=pos++;
        for(int j=0;j<int(quads.size());j++)if(alive[j]){
            auto q=quads[j];
            if(none_of(q.begin(),q.end(),[&](int i){return i/2==k;}))continue;
            alive[j]=false;
            Triple tmp{};int mask=0,h=0;
            for(int i:q)if(i/2==k)mask=i&1;else tmp[h++]=i;
            for(int& i:tmp)i^=mask;
            list[k].push_back(tmp);
        }
    }
 }
 uint64_t pairs(){
    uint64_t cost=0;
    for(int i=0;i<n;i++){
        auto &L=list[i];cost+=L.size()*(L.size()-1)/2;
    }
    return cost;
 }
};

static constexpr int P=32749;
int inv[P],phi;
int mod(int x){return (x%P+P)%P;}
int fmul(int a,int b){return (a*b)%P;}
int sub(int a,int b,int c){return mod(a-b*c);}
struct Scan {
 Case &c;
 int n;int val[MAX][6];
 Set allowed[MAX][MAX];

 unordered_map<long long,int> ids;
 uint64_t ready=0,tested=0,matched=0,bases=0;
 explicit Scan(Case& c):c(c),n(c.n){
   for(int i=0;i<2*n;i++){
      ids[c.key[i]]=i;
      for(int j=0;j<6;j++)val[i][j]=mod(c.v[i][j]);
   }
   unordered_map<long long,Set> lut;
   for(int x=0;x<2*n;x++)for(int y=0;y<2*n;y++)lut[c.key[y]-c.key[x]].set(x);
   for(int x=0;x<2*n;x++)for(int y=0;y<2*n;y++)
       allowed[x][y]=lut.at(c.key[x]-c.key[y]);
 }
 const int left[3][3]={{1,1,1},{-1,-1,1},{-1,1,-1}};
 // Use unsigned golden ratio residual field and row elimination.
 // shape rows a,b,c,e,f,x use e=-D4, f=-D6, x=D5.
 int dest[6][3];
 void init(){
   for(int j=0;j<3;j++)for(int k=0;k<3;k++)dest[j][k]=mod(left[j][k]);
   dest[3][0]=0;dest[3][1]=mod(phi-1);dest[3][2]=mod(-phi);
   dest[4][0]=mod(-phi);dest[4][1]=0;dest[4][2]=mod(phi-1);
   dest[5][0]=0;dest[5][1]=mod(1-phi);dest[5][2]=mod(-phi);
 }
 int basis[5][6],coeff[5][6];int piv[5],miss;
 bool project(int *arr){
   int used=0;
   for(int i=0;i<5;i++){
       int *v=basis[i], *a=coeff[i];
       for(int j=0;j<6;j++)v[j]=val[arr[i]][j],a[j]=int(j==i);
       for(int k=0;k<i;k++){
           int t=v[piv[k]]; if(t==0)continue;
           for(int j=0;j<6;j++)v[j]=sub(v[j],t,basis[k][j]);
           for(int j=0;j<=k;j++)a[j]=sub(a[j],t,coeff[k][j]);
       }
       int j=0;while(j<6&&!v[j])++j;if(j==6)return false;
       piv[i]=j; used|=1<<j; int z=inv[v[j]];
       for(int j=0;j<6;j++)v[j]=fmul(v[j],z),a[j]=fmul(a[j],z);
   }
   miss=__builtin_ctz(63^used);
   return true;
 }
 // Map quotient coordinates into 5 fixed points and one remaining vector.
 void represent(int *v,int *q){
    for(int i=0;i<6;i++)q[i]=0;
    for(int k=0;k<5;k++){
        int a=v[piv[k]];
        if(!a)continue;
        for(int j=k+1;j<5;j++)v[piv[j]]=sub(v[piv[j]],a,basis[k][piv[j]]);
        v[miss]=sub(v[miss],a,basis[k][miss]);
        for(int j=0;j<=k;j++)q[j]=mod(q[j]+a*coeff[k][j]);
    }
    q[5]=v[miss];
 }
 void run(){
  init();Set remain;
  int order[MAX/2];for(int i=0;i<n;i++)order[c.deg[i]]=i;
  for(int place=n-1;place>=0;--place){
    int i=order[place],a=i*2;
    auto &L=c.list[i];
    for(int j=0;j<int(L.size());j++){
      auto r=L[j];int b=r[0],c0=r[1],d=r[2];
      for(int k=0;k<j;k++){
        b=r[0]; c0=r[1]; auto t=L[k];
        if((t[0]/2==b/2)||(t[1]/2==b/2)||(t[2]/2==b/2)||
           (t[0]/2==c0/2)||(t[1]/2==c0/2)||(t[2]/2==c0/2)||
           (t[0]/2==d/2)||(t[1]/2==d/2)||(t[2]/2==d/2))continue;
        ++bases;
        // Both parity classes. A reflection that keeps one cube fixed
        // need not preserve its completion to a dodecahedron.
        for(int parity=0;parity<2;parity++){
        b=r[parity]; c0=r[1-parity];
        int va[]={a,b,c0,t[0],t[1]};
        if(!project(va))continue;
        int q[8][6];int w[6];
        for(int idx=0;idx<8;idx++){
            for(int h=0;h<6;h++)w[h]=mod(c.m[idx][h]); represent(w,q[idx]);
        }
        int first[8]={0,1,2,3,4,5,6,7};
        sort(first,first+8,[&](int i,int j){return q[i][5]<q[j][5];});
        Set avail=remain;
        for(int h: {b,c0,d,t[0],t[1],t[2]}){avail.reset(h);avail.reset(h^1);}
        int out[5][3];
        for(int h=0;h<3;h++)for(int s=0;s<3;s++)out[h][s]=dest[h][s];
        for(int jj=0;jj<3;jj++)for(int kk=0;kk<3;kk++)if(jj!=kk){
           // t[jj]=f, t[kk]=g, t[3-jj-kk]=e
           int f=t[jj],g=t[kk];
           auto options=allowed[b][g]&allowed[f][c0]&avail;
           if(!options.any())continue;
           for(int h=0;h<2;h++)for(int l=0;l<3;l++){
                int pr=(h==jj?1:h==kk?2:0);
                out[h+3][l]=pr==2?mod(-dest[0][l]-dest[3][l]-dest[4][l]):dest[3+pr][l];
           }
           int z[8][3];int len=0;bool ok=true;
           for(int v=0;v<8;v++){
             int h=first[v],r=0;
             for(int l=0;l<3;l++){
                uint64_t m=0;for(int l2=0;l2<5;l2++)m+=unsigned(q[h][l2])*out[l2][l];
                int a=z[h][l]=m%P;r=mod(r+a*a);
             }
             if(q[h][5]==0){
                if(v==0)len=r;else if(len!=r){ok=false;break;}
             }
           }
           if(!ok)continue;
           for(int x=options._Find_first();x<2*n;x=options._Find_next(x)){
             ++ready;
             int l[6];for(int h=0;h<6;h++)w[h]=val[x][h];represent(w,l);
             if(!l[5])continue;
             ++tested;
             int freevec[3];
             for(int h=0;h<3;h++){
                uint64_t u=0;for(int h2=0;h2<5;h2++)u+=unsigned(l[h2])*out[h2][h];
                freevec[h]=fmul(mod(dest[5][h]-int(u%P)),inv[l[5]]);
             }
             int r=0;bool eq=true;
             for(int i=0;i<8;i++){
                int sum=0;
                for(int j=0;j<3;j++){
                    int v=(z[i][j]+freevec[j]*q[i][5])%P;
                    sum=mod(sum+v*v);
                }
                if(i==0)r=sum;else if(r!=sum){eq=false;break;}
             }
             if(eq){
                ++matched;
                #pragma omp critical
                cout<<c.id<<" "<<a<<" "<<b<<" "<<c0<<" "<<t[3-jj-kk]<<" "<<f<<" "<<x<<'\n';
             }
           }
        }
        }
      }
    }
    remain.set(a);remain.set(a+1);
  }
 }
};
int main(){
 inv[1]=1;
 for(int i=2;i<P;i++)inv[i]=P-P/i*inv[P%i]%P;
 for(int i=1;i<P;i++)assert(i*inv[i]%P==1);
 for(phi=1;phi<P&&mod(phi*phi-phi-1);phi++);
 assert(phi<P);
 vector<Case> inputs;
 while(true){Case c;if(!c.read(cin))break;inputs.push_back(move(c));}
 uint64_t total=0,ready=0,passes=0,tested=0;
 #pragma omp parallel for schedule(dynamic,1) reduction(+:total,ready,passes,tested)
 for(Case& c:inputs){
   c.cards(); auto s=make_unique<Scan>(c);s->run();
   total+=s->bases;ready+=s->ready;passes+=s->matched;tested+=s->tested;
 }
 cerr<<inputs.size()<<" inputs; "<<total<<" star pairs; "<<ready<<" intersections; "<<tested<<" tested; "<<passes<<" matches\n";
}
