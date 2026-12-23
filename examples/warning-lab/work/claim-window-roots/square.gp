\\ Independent signed discriminants, without consulting the binary census.
P=1; T=1;
{
for(k=1,256,
  T=T*(x+1-k); P=k*P+T;
  if(k>=2,
    d=poldisc(P);
    if(!d,error("repeated root at ",k));
    v=valuation(d,2);
    u=(d>>v)%8;
    printf("%d %d %d\n",k,v,u)
  )
)
}
