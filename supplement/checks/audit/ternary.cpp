// Exact branching over triples of residues. No root-count theorem used in enumeration.
#include <iostream>
#include <cassert>
#include <vector>
#include <cstdint>
using I = std::int64_t;
struct Profile {
  I p, A, B;
  int l,H;
  std::vector<I> tested,zeros;
  Profile(I p_, I a, I b, int k, int h): p(p_),A(a),B(b),l(k),H(h),tested(h+1),zeros(h+1){}
  void visit(I x,I y,I z,I modulus,int h){
    I u=x*y+x*z+y*z-A;
    I val=u*u-4*(x+y+z)*(x*y*z+B);
    tested[h]++;
    if(val%modulus)return;
    zeros[h]++;
    if(h==H)return;
    for(I a=x;a<modulus*p;a+=modulus)
     for(I b=y;b<modulus*p;b+=modulus)
      for(I c=z;c<modulus*p;c+=modulus)
        visit(a,b,c,modulus*p,h+1);
  }
  void run(I x,I y,I z){
    visit(x,y,z,p,1);
    I prev=1,total=1,scale=1;
    for(int h=1;h<=H;h++){
      if(h>1){total*=p*p*p;scale*=p;assert(tested[h]==prev*p*p*p);}
      I expected;
      if(l!=3)expected=total/scale;
      else if(h<=2)expected=total;
      else if(h==3)expected=total/p;
      else expected=(p*p-1)*(total/scale/p)+zeros[h-2]*p*p*p;
      assert(zeros[h]==expected);
      std::cout<<p<<','<<l<<','<<h<<','<<tested[h]<<','<<total<<','<<zeros[h]<<','<<expected<<'\n';
      prev=zeros[h];
    }
  }
};
int main(){
 std::cout<<"p,branches,h,visited,all_lifts,zeros,predicted\n";
 Profile(3,-1,0,3,7).run(0,1,2);
 Profile(5,-1,0,3,5).run(0,1,4);
 Profile(7,0,1,0,4).run(1,2,4);
 Profile(11,-1,0,1,3).run(0,4,8);
}
