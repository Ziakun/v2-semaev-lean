// Exhaustive weighted quartic evaluations for all residue representatives through p=5.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <cassert>
#include <cstdint>
using namespace std;
using I=int64_t;
using Row=array<I,3>;
using Tuple=array<int,4>;
int main(){
 int p,h,A,B,C;
 while(cin>>p>>h>>A>>B>>C){
  int M=1;
  for(int d=0;d<h;d++)M*=p;
  assert(M<=125);
  Row L[125][125];
  for(I x=0;x<M;x++)for(I y=0;y<M;y++)
    L[x][y]={(x-y)*(x-y)%M,(-2*(x*y*(x+y)+2*A*x*y+B*(x+y)+2*C))%M,
             ((x*y-B)*(x*y-B)-4*C*(x+y+A))%M};
  array<I,6> counts[5][5][5][5]={};
  I weight=0;
  for(int i=0;i<M;i++)for(int j=i;j<M;j++)for(int k=j;k<M;k++)for(int l=k;l<M;l++){
    auto [a,b,c]=L[i][j]; auto [d,e,f]=L[k][l];
    I R=(a*f-c*d)*(a*f-c*d)-(a*e-b*d)*(b*f-c*e);
    int v=0;
    while(v<h&&R%p==0){++v;R/=p;}
    int m=24;
    if(i==l)m=1;
    else if(i==k||j==l)m=4;
    else if(i==j&&k==l)m=6;
    else if(i==j||j==k||k==l)m=12;
    Tuple t={i%p,j%p,k%p,l%p};
    sort(t.begin(),t.end());weight+=m;
    counts[t[0]][t[1]][t[2]][t[3]][v]+=m;
  }
  assert(weight==(I)M*M*M*M);
  for(int i=0;i<p;i++)for(int j=i;j<p;j++)for(int k=j;k<p;k++)for(int l=k;l<p;l++){
    cout<<p<<" "<<h<<" "<<A<<" "<<B<<" "<<C<<" "<<i<<" "<<j<<" "<<k<<" "<<l;
    auto &V=counts[i][j][k][l];
    for(int v=0;v<=h;v++)cout<<" "<<V[v];
    cout<<"\n";
  }
 }
}
