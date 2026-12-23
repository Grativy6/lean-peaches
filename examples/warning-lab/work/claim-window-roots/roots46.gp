\\ Independent root lifts. Work with 46! times the count and its formal derivative.
P=1; T=1;
for(j=1,46,T=T*(x+1-j); P=j*P+T);
D=deriv(P);
value(n) = sum(j=0,46,binomial(n,j));
getroot(i,a) = {
  my(r=i,h=5+a,t=37+a,u,p,d,g,m,s=2^17+3+a);
  for(j=0,37, if(bittest(value(r),2*a+j),r+=2^h);h++);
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
  if(r%2^(5+a)!=i||r>=2^s||lift(subst(P,x,Mod(r,2^(s+t)))),error("root check"));
  return(r)
};
for(n=0,70,if(subst(P,x,n)!=46!*value(n),error("polynomial")));
\\ Enumerate all 1224 positions in a 16-bit period without using the Lean seed list.
A=List(); V=vector(47,j,1);
{
for(n=0,2^21-1,
  if(V[47]==0,listput(A,n));
  forstep(j=47,2,-1,V[j]=(V[j]+V[j-1])%65536)
);
}
if(#A!=1224,error("census"));
\\ A surviving residue r mod 2^(5+a) contributes 2^a positions here.
branches=List();
{
for(i=1,#A,
  n=A[i];
  for(a=0,8,
    r=n%2^(5+a);
    if(valuation(value(r),2)>=2*a && valuation(value(r+2^(5+a))-value(r),2)==2*a,
      listput(branches,[r,a]);break)
  )
);
}
L=Set(Vec(branches));
if(#L!=44||sum(i=1,#L,2^L[i][2])!=1224,error("seed count"));
for(i=1,#L,r=L[i][1];a=L[i][2];printf("%d %d %x\n",r,a,getroot(r,a)));
