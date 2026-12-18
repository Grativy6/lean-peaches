#include <bits/stdc++.h>
using namespace std;
using Z=long long;
const int P=1013;
int mod(Z x){return (x%P+P)%P;}
int inv[P];
struct K{
 int a=0,b=0;
 K operator+(K x)const{return {(a+x.a)%P,(b+x.b)%P};}
 K operator-(K x)const{return {(a+P-x.a)%P,(b+P-x.b)%P};}
 K operator*(K x)const{return {(a*x.a+b*x.b)%P,(b*x.a+a*x.b+b*x.b)%P};}
 K operator*(int x)const{return {mod(a*x),mod(b*x)};}
 bool operator==(K x)const{return a==x.a&&b==x.b;}
 bool operator!=(K x)const{return !(*this==x);}
 bool nz()const{return a||b;}
 K rec()const{
    int n=inv[mod(a*a+a*b-b*b)];assert(n);
    return {mod((a+b)*n),mod(-b*n)};
 }
};
int id,n,s[7][72],D[7][6],pick[7],M[7][6],den[7][7];
Z casecounts[8],basis,normok;
void check(int idx,int l[7],K norm[7]){
 K sys[7][5]{},zero;
 int same=-1;
 for(int j=0;j<7;j++)if(!l[j]){
    if(same>=0 && norm[j]!=norm[same]){casecounts[6]++;return;}
    same=j;
 }
 for(int i=0;i<7;i++){
    for(int j=0;j<3;j++)sys[i][j]=K{M[i][j],M[i][j+3]}*(2*l[i]);
    sys[i][3]={mod(1-l[i]*l[i]),0};
    sys[i][4]=norm[i];
 }
 int q=0;
 for(int j=0;j<4;j++){
    int h=q;while(h<7&&!sys[h][j].nz())h++;
    if(h==7)continue;
    swap(sys[h],sys[q]);
    K f=sys[q][j].rec();
    for(int w=j;w<=4;w++)sys[q][w]=sys[q][w]*f;
    for(int h=0;h<7;h++)if(h!=q&&sys[h][j].nz()){
       auto a=sys[h][j];
       for(int w=j;w<=4;w++)sys[h][w]=sys[h][w]-sys[q][w]*a;
    }
    q++;
 }
 bool ok=true;
 for(int h=q;h<7;h++)if(sys[h][4].nz())ok=false;
 if(q==4&&!ok){casecounts[6]++;return;}
 if(q==4){
   K y{};
   for(int i=0;i<3;i++)y=y+sys[i][4]*sys[i][4];
   if(y!=sys[3][4]){casecounts[7]++;return;}
 }
 if(q!=4&&!ok)casecounts[5]++;
 else casecounts[q]++;
 cout<<id<<" "<<q<<" "<<ok<<" "<<idx;
 for(int i:pick)cout<<" "<<i;
 cout<<"\n";
}
void test(){
 int a[7][14];
 for(int i=0;i<7;i++)for(int j=0;j<7;j++)a[i][j]=s[i][pick[j]],a[i][7+j]=(i==j);
 for(int i=0;i<7;i++){
    int k=i;while(k<7&&!a[k][i])k++;
    if(k==7)return;
    swap(a[i],a[k]);int r=inv[a[i][i]];
    for(int j=i;j<14;j++)a[i][j]=a[i][j]*r%P;
    for(int j=0;j<7;j++)if(j!=i&&a[j][i]){
       int b=P-a[j][i];
       for(int w=i;w<14;w++)a[j][w]=(a[j][w]+b*a[i][w])%P;
    }
 }
 basis++;K norm[7]{};
 for(int i=0;i<7;i++){
    for(int j=0;j<6;j++){
       int u=0;
       for(int k=0;k<7;k++)u+=D[k][j]*a[i][k+7];
       M[i][j]=u%P;
    }
    for(int k=0;k<3;k++){K z{M[i][k],M[i][k+3]};norm[i]=norm[i]+z*z;}
 }
 for(int j=0;j<n;j++){
    int l[7];bool good=true;
    for(int i=6;i>=0;i--){
       int v=0;for(int k=0;k<7;k++)v+=s[k][j]*a[i][k+7];
       l[i]=v%P;
       if(l[i]&&pick[i]>j){good=false;break;}
    }
    if(!good)continue;
    check(j,l,norm);
 }
}
void selectcol(int i,int b){
 if(i==7){test();return;}
 for(int k=b;k<=n+i-7;k++){pick[i]=k;selectcol(i+1,k+1);}
}
int main(){
 inv[1]=1;for(int i=2;i<P;i++)inv[i]=P-(P/i)*inv[P%i]%P;
 while(cin>>id>>n){
    assert(n<=72);
    for(int j=0;j<n;j++)for(int i=0;i<7;i++){int x; cin>>x;s[i][j]=mod(x);}
    for(auto& row:D)for(int& v:row){int x;cin>>x;v=mod(x);}
    assert(cin);
    fill(casecounts,casecounts+8,0);basis=0;selectcol(0,0);
    cerr<<id<<" "<<n<<" "<<basis<<" | ";for(auto x:casecounts)cerr<<x<<" ";cerr<<endl;
 }
}
