\\ Independent calculation on 16 residue classes. Uses exact integer
\\ polynomial values, the formal derivative and Newton lifts.
P=1; T=1;
for(j=1,16,T=T*(x+1-j);P=j*P+T);
D=deriv(P);
value(n)=sum(j=0,16,binomial(n,j));
getroot(i)={
  my(r=i,h=4,t=11,u,p,d,g,m,s=1048578);
  for(j=0,13,if(bittest(value(r),j),r+=2^h);h++);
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
  if(r%16!=i||r>=2^s||lift(subst(P,x,Mod(r,2^(s+t)))),error("root check"));
  return(r)
};
for(n=0,64,if(subst(P,x,n)!=16!*value(n),error("polynomial")));
for(i=0,15,printf("%d %x\n",i,getroot(i)));
