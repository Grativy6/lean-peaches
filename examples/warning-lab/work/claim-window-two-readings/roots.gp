\\ Independent computation for 16 swaps with PARI/GP.
\\ Form the polynomial over the integers. Use its formal derivative
\\ and Newton correction in modular arithmetic after 12 direct digits.
P=1; T=1;
for(j=1,16,T=T*(x+1-j); P=j*P+T);
D=deriv(P);
value(n) = sum(j=0,16,binomial(n,j));
getroot(i,s) = {
  my(r=i,h=16,u,p,d,g,m);
  for(j=0,11, if(bittest(value(r),j),r+=2^(j+4)));
  while(h<s,
    u=min(2*h-11,s);
    m=2^(u+11);
    p=lift(subst(P,x,Mod(r,m)));
    d=lift(subst(D,x,Mod(r,m)));
    if(p%2^(h+11)||valuation(d,2)!=11,error("valuation"));
    g=lift(-Mod(p>>(h+11),2^(u-h))/Mod(d>>11,2^(u-h)));
    r+=g<<h;
    h=u
  );
  if(r%16!=i||r>=2^s||lift(subst(P,x,Mod(r,2^(s+11)))),error("root check"));
  return(r)
};
report(t) = {
  my(s=2^(t+1)+2,r);
  for(i=0,15,
    r=getroot(i,s);
    printf("%d %d %x\n",t,i,r)
  )
};
for(n=0,64,if(subst(P,x,n)!=16!*value(n),error("polynomial")));
forstep(t=10,19,3,report(t));
