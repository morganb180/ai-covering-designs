// Simulated annealing for covering designs C(v,k,t) with N blocks (Nurmela-Ostergard neighborhood).
// usage: cover_sa v k t N maxsec seed T0 Tend [initfile] [outfile]
// Writes a full covering to outfile if found (cost 0).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef uint64_t u64; typedef unsigned __int128 msk;
static inline int pc(msk m){return __builtin_popcountll((u64)m)+__builtin_popcountll((u64)(m>>64));}
static inline int ctz(msk m){return (u64)m? __builtin_ctzll((u64)m) : 64+__builtin_ctzll((u64)(m>>64));}
#define ONE ((msk)1)
static int v,k,t,N;
static u64 binom[100][20];
static msk *blk; static int **pts; // pts[b][0..k-1] sorted
static uint16_t *cnt; static int64_t *upos; static int64_t *ulist; static int64_t nunc;
static u64 rs=88172645463325252ULL;
static inline u64 rnd(){ rs^=rs<<7; rs^=rs>>9; return rs; }
static inline double urand(){ return (rnd()>>11)*(1.0/9007199254740992.0); }
static int ncomb; static int *combs; // combinations of (k-1) choose (t-1) indices
static int ncombk; static int *combsk; // k choose t
static void gencomb(int n,int r,int **out,int *cntp){
  int c=binom[n][r]; *cntp=c; *out=malloc(sizeof(int)*(c*r+1)); int idx[20]; for(int i=0;i<r;i++)idx[i]=i; int p=0;
  if(r==0){return;}
  while(1){ for(int i=0;i<r;i++)(*out)[p*r+i]=idx[i]; p++; int i=r-1; while(i>=0&&idx[i]==n-r+i)i--; if(i<0)break; idx[i]++; for(int j=i+1;j<r;j++)idx[j]=idx[j-1]+1; }
}
static inline int64_t rank_sorted(const int *a,int r){ int64_t s=0; for(int i=0;i<r;i++) s+=binom[a[i]][i+1]; return s; }
static inline void unc_add(int64_t r){ upos[r]=nunc; ulist[nunc++]=r; }
static inline void unc_del(int64_t r){ int64_t p=upos[r]; int64_t last=ulist[--nunc]; ulist[p]=last; upos[last]=p; upos[r]=-1; }
static void add_block(int b,int sign){
  int *P=pts[b]; int a[20];
  for(int c=0;c<ncombk;c++){ for(int i=0;i<t;i++) a[i]=P[combsk[c*t+i]]; int64_t r=rank_sorted(a,t);
    if(sign>0){ if(cnt[r]==0) unc_del(r); cnt[r]++; } else { cnt[r]--; if(cnt[r]==0) unc_add(r);} }
}
// count t-subsets of (others ∪ {x}) containing x where others = P minus element at index skip, with cnt==target
static inline int count_with(const int *P,int skip,int x,int target){
  int o[20]; int m=0; for(int i=0;i<k;i++) if(i!=skip) o[m++]=P[i];
  // o sorted, size k-1 ; insert x
  int a[20]; int res=0; int tm1=t-1;
  for(int c=0;c<ncomb;c++){ int j=0,ins=0; for(int i=0;i<tm1;i++){ int e=o[combs[c*tm1+i]]; if(!ins && x<e){a[j++]=x;ins=1;} a[j++]=e;} if(!ins)a[j++]=x;
    if(cnt[rank_sorted(a,t)]==target) res++; }
  return res;
}
static void setpts(int b){ int m=0; for(int i=0;i<v;i++) if((blk[b]>>i)&1) pts[b][m++]=i; }
int main(int argc,char**argv){
  if(argc<9){fprintf(stderr,"usage\n");return 1;}
  v=atoi(argv[1]);k=atoi(argv[2]);t=atoi(argv[3]);N=atoi(argv[4]); double iters=atof(argv[5]); rs^=(u64)atoll(argv[6])*0x9E3779B97F4A7C15ULL; for(int i=0;i<20;i++)rnd();
  double T0=atof(argv[7]),Tend=atof(argv[8]); const char*init=argc>9?argv[9]:"-"; const char*outf=argc>10?argv[10]:"found.txt";
  for(int n=0;n<100;n++){binom[n][0]=1; for(int r=1;r<20;r++) binom[n][r]= n==0?0: binom[n-1][r-1]+binom[n-1][r];}
  gencomb(k-1,t-1,&combs,&ncomb); gencomb(k,t,&combsk,&ncombk);
  int64_t M=binom[v][t]; cnt=calloc(M,2); upos=malloc(8*M); ulist=malloc(8*M); nunc=0; for(int64_t r=0;r<M;r++) unc_add(r);
  blk=calloc(N,sizeof(msk)); pts=malloc(sizeof(int*)*N); for(int b=0;b<N;b++)pts[b]=malloc(sizeof(int)*k);
  int nb=0;
  if(strcmp(init,"-")){ FILE*f=fopen(init,"r"); int x; while(nb<N){ msk m=0; int ok=1; for(int i=0;i<k;i++){ if(fscanf(f,"%d",&x)!=1){ok=0;break;} m|=ONE<<(x-1);} if(!ok)break; blk[nb++]=m;} fclose(f);
    // if file had more blocks than N, we kept first N; caller shuffles/chooses
  }
  for(;nb<N;nb++){ msk m=0; while(pc(m)<k) m|=ONE<<(rnd()%v); blk[nb]=m; }
  for(int b=0;b<N;b++){ setpts(b); add_block(b,1);} 
  int64_t best=nunc; double T=T0; double maxsec=iters; struct timespec ts0,ts1; clock_gettime(CLOCK_MONOTONIC,&ts0); double el=0;
  int *cand=malloc(sizeof(int)*N); time_t st=time(0);
  fprintf(stderr,"start v=%d k=%d t=%d N=%d uncovered=%lld\n",v,k,t,N,(long long)nunc);
  for(double it=0; nunc>0; it++){
    if(((long long)it & 4095)==0){ clock_gettime(CLOCK_MONOTONIC,&ts1); el=(ts1.tv_sec-ts0.tv_sec)+1e-9*(ts1.tv_nsec-ts0.tv_nsec); if(el>maxsec) break; T=T0*pow(Tend/T0,el/maxsec);} 
    int64_t r=ulist[rnd()%nunc];
    // unrank r -> mask
    msk T_m=0; { int64_t rr=r; int x=v-1; for(int i=t;i>=1;i--){ while(binom[x][i]>rr) x--; T_m|=ONE<<x; rr-=binom[x][i]; x--; } }
    int nc=0; for(int b=0;b<N;b++) if(pc(blk[b]&T_m)==t-1) cand[nc++]=b;
    if(nc==0) { // random block change: force
      int b=rnd()%N; cand[nc++]=b; // fallthrough with possibly larger change: skip
      continue;
    }
    int b=cand[rnd()%nc]; msk miss=T_m&~blk[b]; int y=ctz(miss);
    msk out=blk[b]&~T_m; int no=pc(out); int sel=rnd()%no; msk o2=out; for(int i=0;i<sel;i++) o2&=o2-1; int x=ctz(o2);
    int *P=pts[b]; int xi=0; while(P[xi]!=x) xi++;
    int lost=count_with(P,xi,x,1); // P minus x plus x = P: subsets containing x with cnt==1
    int gained=count_with(P,xi,y,0);
    int delta=lost-gained;
    if(delta<=0 || urand()<exp(-delta/T)){
      add_block(b,-1); blk[b]=(blk[b]&~(ONE<<x))|(ONE<<y); setpts(b); add_block(b,1);
      if(nunc<best){best=nunc;}
    }
    if(((long long)it & 0x3FFFFFF)==0) fprintf(stderr,"it=%.0f T=%.4f unc=%lld best=%lld t=%lds\n",it,T,(long long)nunc,(long long)best,(long)(time(0)-st));
  }
  fprintf(stderr,"end unc=%lld best=%lld\n",(long long)nunc,(long long)best);
  if(nunc==0){ FILE*f=fopen(outf,"w"); for(int b=0;b<N;b++){ for(int i=0;i<k;i++) fprintf(f,"%d%c",pts[b][i]+1,i==k-1?'\n':' ');} fclose(f); printf("FOUND %d %d %d %d\n",v,k,t,N); return 0;}
  printf("FAIL %d %d %d %d best=%lld\n",v,k,t,N,(long long)best); return 2;
}
