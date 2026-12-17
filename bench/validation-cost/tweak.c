#include <secp256k1.h>
#include <secp256k1_extrakeys.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>
/* Times BIP341's commitment check: parse the internal key, tweak it and
 * compare with the output key. The TapTweak hash is not included. */
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static int cmp(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return (x>y)-(x<y);}
int main(void){
  secp256k1_context*c=secp256k1_context_create(SECP256K1_CONTEXT_NONE);
  enum{K=64}; static unsigned char in[K][32],out[K][32],tw[K][32];int par[K];
  for(int i=0;i<K;i++){unsigned char sk[32];memset(sk,7,32);sk[31]=i+1;
    for(int j=0;j<32;j++)tw[i][j]=(unsigned char)(i*31+j*17+3); tw[i][0]&=0x7f;
    secp256k1_keypair kp;secp256k1_xonly_pubkey x,ox;secp256k1_pubkey o;
    if(!secp256k1_keypair_create(c,&kp,sk)||!secp256k1_keypair_xonly_pub(c,&x,0,&kp))return 1;
    secp256k1_xonly_pubkey_serialize(c,in[i],&x);
    if(!secp256k1_xonly_pubkey_tweak_add(c,&o,&x,tw[i]))return 1;
    secp256k1_xonly_pubkey_from_pubkey(c,&ox,&par[i],&o);secp256k1_xonly_pubkey_serialize(c,out[i],&ox);}
  double r[15];
  for(int b=0;b<15;b++){double t=now();for(int n=0;n<6400;n++){int i=n%K;secp256k1_xonly_pubkey x;
      if(!secp256k1_xonly_pubkey_parse(c,&x,in[i])||!secp256k1_xonly_pubkey_tweak_add_check(c,out[i],par[i],&x,tw[i]))return 2;}
    r[b]=(now()-t)/6400;}
  qsort(r,15,sizeof*r,cmp);printf("taproot tweak check: %.0f ns (min %.0f max %.0f)\n",r[7],r[0],r[14]);}
