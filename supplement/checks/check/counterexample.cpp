// SPDX-License-Identifier: Apache-2.0
// S4 on y^2 = x^3 - x. Weights restore the ordered tuples.
// 11^3 is the largest modulus. All modular products use 64-bit integers.
#include <iostream>
#include <vector>
#include <cassert>
#include <cstdint>
using I = std::int64_t;
struct Quadratic {I a,b,c,weight;};
Quadratic slice(I x,I y,I w,I mod) {
  return {(x-y)*(x-y)%mod,(-2*(x+y)*(x*y-1))%mod,
    (x*y+1)*(x*y+1)%mod,w};
}
I resultant(const Quadratic& a,const Quadratic& b,I m){
  const I p=(a.a*b.c-a.c*b.a)%m;
  const I r=(a.a*b.b-a.b*b.a)%m;
  const I t=(a.b*b.c-a.c*b.b)%m;
  return (p*p-r*t)%m;
}
int main(){
  const I N = resultant(slice(11,0,1,10000000000LL),slice(4,4,1,10000000000LL),10000000000LL);
  assert(N==1414436881 && N%121==0 && N%1331!=0);
  std::cout<<"S4(11,0,4,4)="<<N<<" v11=2\n";
  for(I m:{121,1331}){
    std::vector<Quadratic> a,b;
    for(I x=0;x<m;x+=11) for(I y=x;y<m;y+=11){
      const I w=x==y?1:2;
      a.push_back(slice(x,y,w,m));
      b.push_back(slice(x+4,y+4,w,m));
    }
    I n=0,more=0;
    for(const auto& u:a)for(const auto& v:b){
      const I z=resultant(u,v,m);
      assert(z%121==0);
      n+=u.weight*v.weight;
      if(z==0)more+=u.weight*v.weight;
    }
    I l=m/11;
    assert(n==l*l*l*l);
    if(m==1331)assert(more*11==n);
    std::cout<<"modulus="<<m<<" determinants="<<a.size()*b.size()
       <<" ordered="<<n<<" v>=2="<<n<<" divisible_by_modulus="<<more<<"\n";
  }
}
