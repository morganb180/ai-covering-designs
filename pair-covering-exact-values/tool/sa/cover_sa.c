/* Simulated annealing for (v,k,2) coverings with b blocks. Usage: cover_sa v k b seed iters [T0] [init_file]
   Cost = number of uncovered pairs. Move: replace one point of one block by a point not in it.
   Writes blocks (1-based) to stdout when cost reaches 0. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define MV 128
#define MB 64
int v,k,b; int blk[MB][MV]; unsigned char in[MB][MV]; int cnt[MV][MV];
static unsigned long long s; static inline unsigned long long rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
static inline double ur(){return (rnd()>>11)*(1.0/9007199254740992.0);}
int main(int argc,char**argv){
 v=atoi(argv[1]);k=atoi(argv[2]);b=atoi(argv[3]);s=strtoull(argv[4],0,10)*2654435761ULL+12345;long long it=atoll(argv[5]);
 double T0=argc>6?atof(argv[6]):1.0;
 for(int i=0;i<b;i++){ /* random init */ int c=0; memset(in[i],0,MV); while(c<k){int p=rnd()%v; if(!in[i][p]){in[i][p]=1;blk[i][c++]=p;}}}
 for(int i=0;i<b;i++)for(int x=0;x<k;x++)for(int y=x+1;y<k;y++){cnt[blk[i][x]][blk[i][y]]++;cnt[blk[i][y]][blk[i][x]]++;}
 int cost=0; for(int x=0;x<v;x++)for(int y=x+1;y<v;y++)if(!cnt[x][y])cost++;
 int best=cost; double T=T0;
 for(long long t=0;t<it;t++){
  if((t&0xFFFFF)==0){T=T0*(1.0-(double)t/it)+0.02; if(t%(1LL<<26)==0)fprintf(stderr,"t=%lld cost=%d best=%d T=%.3f\n",t,cost,best,T);}
  int i=rnd()%b, xi=rnd()%k, p=blk[i][xi], q; do q=rnd()%v; while(in[i][q]);
  int d=0;
  for(int y=0;y<k;y++){int z=blk[i][y]; if(z==p)continue; if(cnt[p][z]==1)d++; if(cnt[q][z]==0)d--;}
  if(d<=0 || ur()<exp(-d/T)){
   for(int y=0;y<k;y++){int z=blk[i][y]; if(z==p)continue; cnt[p][z]--;cnt[z][p]--;cnt[q][z]++;cnt[z][q]++;}
   in[i][p]=0;in[i][q]=1;blk[i][xi]=q;cost+=d;
   if(cost<best){best=cost;}
   if(cost==0){for(int a=0;a<b;a++){for(int y=0;y<k;y++)printf("%d%c",blk[a][y]+1,y==k-1?'\n':' ');} fprintf(stderr,"FOUND t=%lld\n",t);return 0;}
  }
 }
 fprintf(stderr,"best=%d\n",best); return 1;
}
