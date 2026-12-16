// SPDX-License-Identifier: MIT
// Finite verification for R5. All operations in prime fields, p <= 1009.
// One representative per scaling orbit (all smooth models at p=3).
// Short models are represented as (a,b,c)=(0,A,B) in y^2=x^3+a x^2+b x+c.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Verification requires enabled assertions"
#endif
using namespace std;
static int p,eta;
static vector<int> inv,sqr;
static long long pair_tests=0,order_tests=0;
static int mod(long long a){int z=int(a%p);return z<0?z+p:z;}
static int product(int x,int y){return (x*y)%p;}
static void init(int n){
    p=n; inv.assign(p,0);sqr.assign(p,-1);
    inv[1]=1;sqr[0]=0;
    for(int i=1;i<p;i++){
        if(i>1)inv[i]=p-product(p/i,inv[p%i]);
        assert(product(i,inv[i])==1);
        sqr[product(i,i)]=i;
    }
    eta=2;while(sqr.at(eta)>=0)eta++;
}
static int val(int x,int l){int e=0;assert(x>0);while(x%l==0){++e;x/=l;}return e;}
static bool prime(int n){for(int q=2;q*q<=n;++q)if(n%q==0)return false;return n>=2;}
static vector<int> factors(int n){
    vector<int> f;for(int q=2;q*q<=n;q++)if(n%q==0){
        f.push_back(q);while(n%q==0)n/=q;
    }
    if(n>1)f.push_back(n);
    return f;
}
struct Model{
    int a,b,c,wt;
    int eval(int x) const{return (((x+a)*x+b)%p*x+c)%p;}
    bool smooth() const {
        long long A=a,B=b,C=c;
        return mod(A*A*B*B-4*B*B*B-4*A*A*A*C-27*C*C+18*A*B*C)!=0;
    }
    Model twist(int d) const{
        int d2=product(d,d);
        return {product(d,a),product(d2,b),product(product(d2,d),c),wt};
    }
};
static vector<Model> representatives(){
    vector<Model> ms;
    if(p==3){
        for(int a=0;a<p;++a)for(int b=0;b<p;++b)for(int c=0;c<p;++c){
            Model E{a,b,c,1};if(E.smooth())ms.push_back(E);
        }
        assert(ms.size()==18);return ms;
    }
    for(int x=1;x<p;x++){
        Model E{0,x,x,p-1};
        if(E.smooth())ms.push_back(E);
    }
    for(int d:{1,eta})ms.push_back({0,d,0,(p-1)/2});
    vector<char> seen(p);
    for(int c=1;c<p;++c)if(!seen[c]){
        ms.push_back({0,0,c,(p-1)/gcd(3,p-1)});
        for(int d=1;d<p;d++)seen[product(c,product(d,product(d,d)))]=1;
    }
    // Confirm that orbits enumerate all smooth (b,c) once, with the announced weights.
    vector<char> hit(p*p);int total=0;
    for(auto E:ms){
        assert(E.smooth());int num=0;
        for(int d=1;d<p;d++){
            Model T=E.twist(d);int id=T.b*p+T.c;
            if(!hit[id]){hit[id]=1;num++;}
        }
        assert(num==E.wt);total+=num;
    }
    assert(total==p*(p-1));
    for(int b=0;b<p;b++)for(int c=0;c<p;c++){
        Model E{0,b,c,0}; assert((hit[p*b+c]!=0)==E.smooth());
    }
    return ms;
}
struct Pt{ int x=-1,y=0; bool zero() const {return x==-1;} };
using Key=pair<int,int>; // order and first invariant factor
using Pair=pair<Key,Key>;
struct Side{
    Model E;
    int d; // abscissa on the twist is d*x
    vector<Pt> pts; // one point above each valid finite abscissa
    vector<int> orders;
    int m=1,u=0,v=0,line=-1;
    explicit Side(const Model &base,int scale,bool direct):E(base.twist(scale)),d(scale){
        assert(E.smooth());
        for(int x=0;x<p;x++){
            int y=sqr[E.eval(x)];if(y<0)continue;
            pts.push_back({x,y});m+=1+(y!=0);
        }
        assert(abs(m-p-1)*abs(m-p-1)<=4*p);
        auto fac=factors(m);
        int exponent=1;Pt peg;
        for(auto P:pts){
            if(!direct&&exponent==m)break;
            int h=order(P,fac);if(direct)orders.push_back(h);
            if(exponent==1||val(h,2)>val(exponent,2))peg=P;
            exponent=lcm(exponent,h);
        }
        v=exponent;u=m/v;
        assert(m==u*v&&v%u==0&&(p-1)%u==0);
        if(u%2==0&&val(u,2)<val(v,2)){
            Pt T=mul(peg,1<<(val(v,2)-1));
            int odd=v>>val(v,2); T=mul(T,odd);
            assert(T.y==0&&!T.zero());line=coord(T);
        }
    }
    Key key()const{return {m,u};}
    int coord(Pt T)const{return T.zero()?-1:product(T.x,inv[d]);}
    Pt add(Pt P,Pt Q)const{
        if(P.zero())return Q;
        if(Q.zero())return P;
        int h;
        if(P.x==Q.x){
            if(P.y!=Q.y||!P.y)return {};
            h=product((3*P.x*P.x+2*E.a*P.x+E.b)%p,inv[(2*P.y)%p]);
        }else h=product(Q.y-P.y+p,inv[(Q.x-P.x+p)%p]);
        int x=(h*h-E.a-P.x-Q.x+3*p)%p;
        int y=(h*(P.x-x+p)-P.y+p)%p;
        return {x,y};
    }
    Pt mul(Pt P,int n)const{
        Pt R;
        while(n){if(n%2)R=add(R,P);n>>=1;if(n)P=add(P,P);}
        return R;
    }
    int order(Pt P,const vector<int>& fac)const{
        int t=m;
        assert(mul(P,m).zero());
        for(int q:fac)while(t%q==0&&mul(P,t/q).zero())t/=q;
        return t;
    }
    // A basis X,Y of orders v,u, followed by the orbit of its reduction on H.
    // Generate the full table of abscissas (including the point at infinity).
    vector<int> tabulate(Pt X,Pt Y)const{
        vector<int> R; R.reserve(m);
        Pt Q;
        for(int j=0;j<u;++j){
            Pt P=Q;
            for(int i=0;i<v;++i){R.push_back(coord(P));P=add(P,X);}
            assert(P.x==Q.x&&P.y==Q.y);
            Q=add(Q,Y);
        }
        assert(Q.zero());
        return R;
    }
    vector<vector<int>> bases()const{
        if(m==1)return {{-1}};
        int k=0;while(orders.at(k)!=v)++k;
        Pt X=pts[k],Y;
        if(u>1){
            // All elements of order u are in (v/u)*E[v] on the large cyclic summand.
            // Enumerate candidates in E[u] obtained by multiplying points by projection
            // scalars until one of order u with <X> intersection zero is found.
            vector<char> inner(p);Pt Q;
            for(int i=1;i<v;i++){Q=add(Q,X);assert(!Q.zero());inner.at(Q.x)=1;}
            auto fac=factors(u);
            for(size_t i=0;i<pts.size();++i){
                if(orders[i]%u)continue;
                Pt R=mul(pts[i],orders[i]/u);
                bool works=true;
                for(int l:fac){
                    Pt T=mul(R,u/l);
                    if(T.zero()||inner[T.x]){works=false;break;}
                }
                if(works){Y=R;break;}
            }
            assert(!Y.zero());
        }
        vector<pair<Pt,Pt>> todo{{X,Y}};
        set<pair<int,int>> seen;
        vector<vector<int>> tables;
        while(!todo.empty()){
            auto [R,S]=todo.back();todo.pop_back();
            int x=v%2?-1:coord(mul(R,v/2)),y=u%2?-1:coord(mul(S,u/2));
            if(!seen.emplace(x,y).second)continue;
            auto tab=tabulate(R,S);
            assert(count(tab.begin(),tab.end(),-1)==1);
            tables.push_back(move(tab));
            if(u%2==0){
                todo.emplace_back(R,add(S,mul(R,v/u)));
                if((v/u)%2==1)todo.emplace_back(add(R,S),S);
            }
        }
        assert(tables.size()==(u%2?1U:((v/u)%2?6U:2U)));
        return tables;
    }
};
struct Fibre {
    short a=-1,b=-1;
    bool operator==(const Fibre& t) const {return a==t.a&&b==t.b;}
};
static Fibre make(int a,int b=-1){
    if(a==b)b=-1;
    if(b>=0&&a>b)swap(a,b);
    return {short(a),short(b)};
}
struct Table{
    vector<Fibre> f;
    const Fibre& get(int i,int j)const{return f[i*p+j];}
    explicit Table(const Model& E):f(p*p){
        const auto [a,b,c,wt]=E;
        (void)wt;
        for(int x=0;x<p;++x)for(int y=x;y<p;++y){
            int r=product(x,y),s=x+y;
            int A=(x-y)*(x-y)%p;
            int B=mod(-2*r*(s+2*a)-2*b*s-4*c);
            int C=mod(r*r-2*b*r-4*c*(s+a)+b*b);
            Fibre z;
            if(!A){
                if(B)z=make(product(p-C,inv[B]));
                else assert(C!=0);
            }else{
                int q=sqr[mod(B*B-4*A*C)];
                if(q>=0){
                    int d=inv[(2*A)%p];
                    z=make(product(p-B+q,d),product(2*p-B-q,d));
                }
            }
            f[x*p+y]=z;f[y*p+x]=z;
        }
    }
    // Derive the two sides, their exponent and every point order from S3 alone.
    Pair recover(const vector<Side>& G)const{
        int h=1; vector<int> cl(p,-1),m(2,0),ex(2,1),roots;
        for(int x=0;x<p;++x){
            if(get(x,x).a<0){cl[x]=-2;++h;continue;}
            for(int j=0;j<int(roots.size());j++)if(get(x,roots[j]).a>=0){cl[x]=j;break;}
            if(cl[x]<0){cl[x]=int(roots.size());roots.push_back(x);}
            assert(cl[x]<2);m[cl[x]]+=2;
        }
        assert(h==1||h==2||h==4);
        for(int j=0;j<2;++j){m[j]+=h;if(h>1)ex[j]=2;}
        vector<int> actual(p);
        for(const Side& side:G)for(size_t i=0;i<side.pts.size();++i){
            int x=side.coord(side.pts[i]);
            assert(!actual[x]||actual[x]==side.orders[i]);actual[x]=side.orders[i];
        }
        for(int x=0;x<p;++x){
            int n=1,i=x,prev=-1;
            while(i>=0){
                Fibre z=get(x,i);
                int u=z.a,v=z.b;
                if(i!=x){
                    assert(u>=0);
                    if(v<0)v=u; // doubled output when one input is a branch
                }
                assert(prev==u||prev==v);
                int next=prev==u?v:u;
                prev=i;i=next;n++;
                assert(n<=2*p+2);
            }
            assert(n==actual[x]);order_tests++;
            if(cl[x]>=0)ex[cl[x]]=lcm(ex[cl[x]],n);
            else assert(n==2);
        }
        for(int x=0;x<p;x++)if(cl[x]>=0)for(int y=0;y<p;y++)if(cl[y]>=0)
            assert((cl[x]==cl[y])==(get(x,y).a>=0));
        Pair key={{m[0],m[0]/ex[0]},{m[1],m[1]/ex[1]}};
        if(key.first>key.second)swap(key.first,key.second);
        return key;
    }
    void verify(const Table& target,const vector<int>& pi)const{
        vector<int> a=pi;sort(a.begin(),a.end());
        for(int i=0;i<p;i++)assert(a[i]==i);
        auto image=[&](int x){return x<0?-1:pi[x];};
        for(int x=0;x<p;x++)for(int y=0;y<p;y++){
            Fibre z=get(x,y);
            assert(make(image(z.a),image(z.b))==target.get(pi[x],pi[y]));
            pair_tests++;
        }
    }
};
struct Anchor{
    int index;
    Table table;
    vector<vector<int>> basis;
};
static vector<int> glue(const vector<vector<vector<int>>>& bases,const Anchor& a){
    for(const auto& b0:bases[0])for(const auto& b1:bases[1]){
        vector<int> pi(p,-1);bool ok=true;
        for(int j=0;j<2;++j){
            const auto& b=j?b1:b0;
            assert(a.basis[j].size()==b.size());
            for(int i=1;i<int(b.size());++i){
                int x=b[i],y=a.basis[j][i];assert(x>=0&&y>=0);
                if(pi[x]>=0&&pi[x]!=y){ok=false;break;}
                pi[x]=y;
            }
            if(!ok)break;
        }
        if(ok)return pi;
    }
    assert(false);return {};
}
static set<Pair> predicted(){
    auto opts=[](int m){
        vector<int> v;for(int d=1;d*d<=m;++d)
            if((p-1)%d==0&&m%(d*d)==0)v.push_back(d);
        return v;
    };
    set<Pair> S;
    for(int t=0;t*t<=4*p;t++){
        int m=p+1-t,n=p+1+t;
        for(int u:opts(m))for(int v:opts(n))if(u%2==v%2)
            S.insert({{m,u},{n,v}});
    }
    return S;
}
int main(int argc,char** argv){
    int maxp=argc>1?atoi(argv[1]):1009, lim=argc>2?atoi(argv[2]):251;
    assert(3<=lim&&lim<=maxp&&maxp<=1009);
    ofstream counts("counts.csv"),pairs("pairs.csv"),cert("permutations.csv");
    assert(counts&&pairs&&cert);
    counts<<"p,orbits_or_models,weighted_models,both_distinguished_reps,both_distinguished_weighted,types_mod_p,p_torsion_splits,types_Qp_predicted,direct_members,direct_classes,verified_pair_fibres\n";
    pairs<<"p,m,u,n,v,representatives,weighted\n";
    cert<<"p,model,a,b,c,weight,m,u,n,v,anchor,permutation\n";
    long long reps=0,weight=0,classes=0,dist=0,distweight=0,directreps=0,directclasses=0;
    int primes=0,smallprimes=0;
    for(int prime0=3;prime0<=maxp;prime0+=2)if(prime(prime0)){
        init(prime0);primes++;
        bool direct=p<=lim;
        auto models=representatives();map<Pair,pair<int,int>> summary;map<Pair,Anchor> targets;
        int wt=0,marks=0,markweight=0,index=0;
        long long tests=pair_tests;
        for(auto E:models){
            vector<Side> G;
            G.emplace_back(E,1,direct);G.emplace_back(E,eta,direct);
            if(G[0].key()>G[1].key())swap(G[0],G[1]);
            assert(G[0].m+G[1].m==2*p+2);
            if(G[0].line>=0&&G[1].line>=0){
                assert(G[0].line!=G[1].line);marks++;markweight+=E.wt;
            }
            Pair key={G[0].key(),G[1].key()};
            auto& g=summary[key];g.first++;g.second+=E.wt;wt+=E.wt;
            if(direct){
                Table relation(E);
                assert(relation.recover(G)==key);
                vector<vector<vector<int>>> choices{G[0].bases(),G[1].bases()};
                if(!targets.count(key))
                    targets.emplace(key,Anchor{index,relation,{choices[0][0],choices[1][0]}});
                const auto& a=targets.at(key);
                auto pi=glue(choices,a);relation.verify(a.table,pi);
                cert<<p<<','<<index<<','<<E.a<<','<<E.b<<','<<E.c<<','<<E.wt<<','
                    <<key.first.first<<','<<key.first.second<<','<<key.second.first<<','
                    <<key.second.second<<','<<a.index<<',';
                for(int i=0;i<p;++i)cert<<(i?" ":"")<<pi[i];
                cert<<'\n';
            }
            ++index;
        }
        auto theory=predicted();assert(theory.size()==summary.size());
        int splits=0;
        for(auto& [key,g]:summary){
            assert(theory.count(key)==1);
            auto [m,u]=key.first;auto [n,v]=key.second;
            if(m%p==0||n%p==0)splits++;
            pairs<<p<<','<<m<<','<<u<<','<<n<<','<<v<<','<<g.first<<','<<g.second<<'\n';
        }
        int types=int(summary.size());
        assert(wt==(p==3?18:p*(p-1)));
        assert(splits==1+(p%9==7)+(p==3||p==5));
        counts<<p<<','<<index<<','<<wt<<','<<marks<<','<<markweight<<','<<types<<','<<splits<<','<<types+splits;
        if(direct){
            smallprimes++;directreps+=index;directclasses+=types;
            assert(pair_tests-tests==1LL*index*p*p);
            counts<<','<<index<<','<<types<<','<<pair_tests-tests;
        }else counts<<",,,";
        counts<<'\n';counts.flush();
        reps+=index;weight+=wt;classes+=types;dist+=marks;distweight+=markweight;
    }
    cout<<"Odd prime fields through "<<maxp<<": "<<primes<<'\n'
        <<"Representatives "<<reps<<", represented equations "<<weight<<'\n'
        <<"Both distinguished lines defined "<<dist<<", weighted "<<distweight<<", coincidences 0\n"
        <<"Sum of residual class counts "<<classes<<", missing predicted labels 0, unexpected labels 0\n"
        <<"Direct S3 through "<<lim<<" over "<<smallprimes<<" prime fields\n"
        <<"Direct representatives "<<directreps<<", types "<<directclasses<<", non-anchor permutations "<<directreps-directclasses<<"\n"
        <<"Checked ordered-pair fibres "<<pair_tests<<", orders derived from the ternary relation "<<order_tests<<"\n"
        <<"No disagreement between S3 and the pair of groups. The Qp column uses the local theorem.\n";
    assert(counts&&pairs&&cert);
}

