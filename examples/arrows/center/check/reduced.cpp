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
int sparse=0,id,n,s[7][72],D[7][6],pick[7],M[7][6],den[7][7];
Z casecounts[8],basis,normok;
void test(){
 if(sparse && pick[5]<n-sparse)return;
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
 for(int h=0;h<2;h++){
    int c=0; for(auto u:norm)c+=u==norm[h];
    if(c>=(sparse?7:6)){cout<<id;for(int x:pick)cout<<" "<<x;cout<<"\n";casecounts[0]++;return;}
 }
}
void selectcol(int i,int b){
 if(i==7){test();return;}
 for(int k=b;k<=n+i-7;k++){pick[i]=k;selectcol(i+1,k+1);}
}
int main(int argc,char**argv){
 inv[1]=1;for(int i=2;i<P;i++)inv[i]=P-(P/i)*inv[P%i]%P;
 while(true){if(argc>1)cin>>sparse; if(!(cin>>id>>n))break;
    assert(n<=72);
    for(int j=0;j<n;j++)for(int i=0;i<7;i++){int x; cin>>x;s[i][j]=mod(x);}
    for(auto& row:D)for(int& v:row){int x;cin>>x;v=mod(x);}
    assert(cin);
    fill(casecounts,casecounts+8,0);basis=0;selectcol(0,0);
    cerr<<id<<" "<<n<<" "<<basis<<" "<<casecounts[0]<<endl;
 }
}
