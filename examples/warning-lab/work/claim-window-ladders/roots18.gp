\\ Independent root lifts. Work with 18! times the count and its formal derivative.
P=1; T=1;
for(j=1,18,T=T*(x+1-j); P=j*P+T);
D=deriv(P);
value(n) = sum(j=0,18,binomial(n,j));
getroot(i,a) = {
  my(r=i,h=4+a,t=12+a,u,p,d,g,m,s=2^20+2+a);
  for(j=0,13, if(bittest(value(r),2*a+j),r+=2^h);h++);
  while(h<s,
    u=min(2*h-t,s);
    m=2^(u+t);
    p=lift(subst(P,x,Mod(r,m)));
    d=lift(subst(D,x,Mod(r,m)));
    if(p%2^(h+t)||valuation(d,2)!=t,error("valuation"));
    g=lift(-Mod(p>>(h+t),2^(u-h))/Mod(d>>t,2^(u-h)));
    r+=g<<h;
    h=u
  );
  if(r%2^(4+a)!=i||r>=2^s||lift(subst(P,x,Mod(r,2^(s+t)))),error("root check"));
  return(r)
};
for(n=0,70,if(subst(P,x,n)!=18!*value(n),error("polynomial")));
\\ Enumerate all 168 positions in a 12-bit period without using the Lean seed list.
A=select(n->!(value(n)%4096),vector(65536,n,n-1));
if(#A!=168,error("census"));
\\ A surviving residue r mod 2^(4+a) contributes 2^a positions here.
branches=List();
{
for(i=1,#A,
  n=A[i];
  for(a=0,6,
    r=n%2^(4+a);
    if(valuation(value(r),2)>=2*a && valuation(value(r+2^(4+a))-value(r),2)==2*a,
      listput(branches,[r,a]);break)
  )
);
}
L=Set(Vec(branches));
if(#L!=18||sum(i=1,#L,2^L[i][2])!=168,error("seed count"));
for(i=1,#L,r=L[i][1];a=L[i][2];printf("%d %d %x\n",r,a,getroot(r,a)));
