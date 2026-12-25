// C++17. Projection of the (3,4,5) coefficient equations over finite fields.
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <cassert>
#include <algorithm>
using namespace std;
using I=long long;

struct Field {
 int p;
 vector<int> inv,root;
 explicit Field(int q): p(q),inv(q),root(q,-1) {
   inv[1]=1;
   for(int i=2;i<p;++i)inv[i]=p-(I)(p/i)*inv[p%i]%p;
   for(int i=0;i<p;++i)root[red((I)i*i)]=i;
 }
 inline int red(I a) const {int r=a%p;return r<0?r+p:r;}
 // Return the three constraints at degrees 4,3,2.
 struct Residues {int r4,r3,r2;};
 Residues check(I a,I b,I e,I f) const {
   const I c=red((4*a+1)*inv[3]),d=red((4*b+2*f)*inv[3]);
   const I u=red((3*e+3*c*c-6*a*a-f*f)*inv[2]);
   const I v=red((6*c*d-12*a*b-2*f*u)*inv[2]);
   const I w=red((6*c*e+3*d*d+c*c*c-4*a*a*a-6*b*b-2*f*v-u*u)*inv[2]);
   const I h=red((6*d*e+3*c*c*d-12*a*a*b-2*f*w-2*u*v)*inv[2]);
   return {red(3*e*e+3*c*c*e+3*c*d*d-a*a*a*a-12*a*b*b-2*f*h-2*u*w-v*v),
           red(6*c*d*e+d*d*d-4*a*a*a*b-4*b*b*b-2*u*h-2*v*w),
           red(3*c*e*e+3*d*d*e-6*a*a*b*b-2*v*h-w*w)};
 }
 bool possible(int f) const {
   for(int a=0;a<p;++a)for(int e=0;e<p;++e) {
     const I c=check(a,0,e,f).r4;
     const I r=check(a,1,e,f).r4;
     const I l=check(a,-1,e,f).r4;
     const I d=red((r-l)*inv[2]),g=red(r-c-d);
     auto hit=[&](int b) {
       auto R=check(a,b,e,f);
       assert(R.r4==0);
       return !R.r3 && !R.r2;
     };
     if(g) {
       int v=root[red(d*d-4*g*c)];
       if(v<0) continue;
       I z=inv[red(2*g)];
       if(hit(red((v-d)*z)) || (v && hit(red((-v-d)*z))))return true;
     } else if(d) {
       if(hit(red(-c*inv[d])))return true;
     } else if(!c) {
       for(int b=0;b<p;++b)if(hit(b))return true;
     }
   }
   return false;
 }
};
bool prime(int p) {
  for(int i=2;i*i<=p;++i)if(p%i==0)return false;
  return p>=2;
}
using Word=unsigned long long;
struct Mask {
 int p;
 vector<vector<Word>> blocks;
 Mask(const Field& F,int H): p(F.p),blocks(p,vector<Word>(1+H/64,0)) {
   vector<int> ok(p);
   for(int i=0;i<=p/2;++i) ok[(p-i)%p]=ok[i]=F.possible(i);
   for(int j=0;j<p;++j) for(int i=0;i<=H;++i)
     if(!j || ok[F.red(i*F.inv[j])]) blocks[j][i/64]|=1ULL<<(i%64);
 }
};
int main(int argc,char** argv) {
 int H=argc>1?atoi(argv[1]):65535, limit=argc>2?atoi(argv[2]):1000;
 if(H<=0 || H>131071 || limit<191 || limit>1000) return 2;
 vector<pair<int,int>> candidates;
 vector<Mask> sieve;
 for(int p=5;p<=191;++p) {
   if(!prime(p) || p==13)continue;
   Field F(p);
   if(F.root[F.red(-6)]==-1)sieve.emplace_back(F,H);
 }
 vector<Word> row(1+H/64);
 for(int j=1;j<=H;++j) {
    fill(row.begin(),row.end(),~0ULL);
    for(const auto& S:sieve) {
       const auto& mask=S.blocks[j%S.p];
       for(size_t k=0;k<row.size();++k) row[k]&=mask[k];
    }
    for(size_t k=0;k<row.size();++k) for(Word w=row[k];w;w&=w-1) {
       int i=int(64*k)+__builtin_ctzll(w);
       if(gcd(i,j)==1)candidates.emplace_back(i,j);
    }
 }
 printf("H=%d, after %zu primes through 191 remaining=%zu\n",H,sieve.size(),candidates.size());
 fflush(stdout);
 for(int p=193;p<=limit && !candidates.empty();++p) {
   if(!prime(p))continue;
   Field F(p);
   if(F.root[F.red(-6)]!=-1)continue;
   vector<int> ok(p,-1);
   candidates.erase(remove_if(candidates.begin(),candidates.end(),[&](pair<int,int> t){
       if(t.second%p==0)return false;
       int f=F.red(t.first*F.inv[t.second%p]);
       f=min(f,p-f);
       if(ok[f]<0)ok[f]=F.possible(f);
       return !ok[f];
   }),candidates.end());
   printf("p=%d remaining=%zu\n",p,candidates.size());
   fflush(stdout);
 }
 if(candidates.size()<500)for(auto t:candidates)printf("f=%d/%d\n",t.first,t.second);
 if(candidates.empty())puts("No rational coefficient f in the stated height range can work.");
}
