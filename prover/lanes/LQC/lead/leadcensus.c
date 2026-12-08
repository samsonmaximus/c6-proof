// Lead check of the class (b) census, independent of the lane's census.c (not read).
// Class (b): full diagonal. Off-diagonal arc set A (30 ordered pairs of colours).
//  total support  <=> every arc (a,b) lies on a directed cycle  <=> b reaches a;
//  non-sc         <=> for each of the 10 splits B some arc joins B and its complement
//                     (flip mode is always violated by the diagonal).
// Count orbits under S6 x Z2 (colour permutations, exchange of u and v) by Burnside:
//  (1/1440) * sum over group elements g of #{A with the property, g(A) = A}.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int arcid[6][6], arca[30], arcb[30];
static unsigned crossmask[10];
static int good(unsigned A){
    for(int s=0;s<10;s++) if(!(A & crossmask[s])) return 0;
    unsigned char r[6];
    for(int a=0;a<6;a++){ r[a]=1<<a; }
    for(int i=0;i<30;i++) if(A>>i&1) r[arca[i]] |= 1<<arcb[i];
    for(int k=0;k<6;k++) for(int a=0;a<6;a++) if(r[a]>>k&1) r[a]|=r[k];
    for(int i=0;i<30;i++) if(A>>i&1) if(!(r[arcb[i]]>>arca[i]&1)) return 0;
    return 1;
}
int main(){
    int n=0; for(int a=0;a<6;a++) for(int b=0;b<6;b++) if(a!=b){arcid[a][b]=n; arca[n]=a; arcb[n]=b; n++;}
    int s=0;
    for(int m=0;m<64;m++) if(__builtin_popcount(m)==3 && (m&1)){ unsigned x=0; for(int i=0;i<30;i++) if(((m>>arca[i])&1)!=((m>>arcb[i])&1)) x|=1u<<i; crossmask[s++]=x; }
    int p[6]={0,1,2,3,4,5}; unsigned long long total=0; long nel=0;
    // iterate over all 720 permutations (simple recursion via counting in factorial base)
    int perm[720][6]; int np=0;
    int c[6]={0}; memcpy(perm[np++],p,sizeof p);
    for(int i=0;i<6;){ if(c[i]<i){ int j=(i%2==0)?0:c[i]; int t=p[j]; p[j]=p[i]; p[i]=t; memcpy(perm[np++],p,sizeof p); c[i]++; i=0;} else {c[i]=0;i++;} }
    if(np!=720){printf("perm count %d\n",np);return 1;}
    // cache by (cycle type, sw): fixed counts depend only on the conjugacy class in S6 x Z2
    static unsigned long long cache[2][64]; static char have[2][64];
    for(int sw=0;sw<2;sw++) for(int q=0;q<720;q++){
        int *pi=perm[q]; int seen[6]={0}, key=0;                       // key: sorted cycle type encoded
        int lens[6],nl=0; for(int a=0;a<6;a++) if(!seen[a]){int l=0,x=a; while(!seen[x]){seen[x]=1;x=pi[x];l++;} lens[nl++]=l;}
        int cnt[7]={0}; for(int i=0;i<nl;i++) cnt[lens[i]]++;
        key = cnt[2] + 4*cnt[3] + 12*cnt[4] + 24*cnt[5] + 48*cnt[6];    // injective on the 11 cycle types of S6 (cnt[2]<=3, cnt[3]<=2)
        if(!have[sw][key]){
            int orb[30]; int no=0; unsigned omask[30]; for(int i=0;i<30;i++) orb[i]=-1;
            for(int i=0;i<30;i++) if(orb[i]<0){ unsigned m=0; int x=i; while(orb[x]<0){orb[x]=no; m|=1u<<x; int a=pi[arca[x]], b=pi[arcb[x]]; x= sw? arcid[b][a]:arcid[a][b];} omask[no++]=m; }
            unsigned long long f=0;
            for(unsigned long long t=0;t<(1ull<<no);t++){ unsigned A=0; unsigned long long u=t; while(u){int j=__builtin_ctzll(u); A|=omask[j]; u&=u-1;} f+=good(A); }
            cache[sw][key]=f; have[sw][key]=1;
            fprintf(stderr,"class sw=%d key=%d orbits=%d fixed=%llu\n",sw,key,no,f);
        }
        total+=cache[sw][key]; nel++;
    }
    printf("group elements %ld, sum of fixed points %llu, orbits %llu, remainder %llu\n", nel, total, total/1440, total%1440);
    return 0;
}
