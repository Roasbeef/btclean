/* Single-core verification and hashing costs, in nanoseconds (median of 15 batches). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <openssl/evp.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/bn.h>
#include <openssl/provider.h>
#include <secp256k1.h>
#include <secp256k1_extrakeys.h>
#include <secp256k1_schnorrsig.h>
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static int cmp(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return (x>y)-(x<y);}
#define BENCH(name,iters,body) do{double r[15];for(int _k=0;_k<15;_k++){double s=now();for(int _i=0;_i<(iters);_i++){body;}r[_k]=(now()-s)/(iters);}qsort(r,15,sizeof(double),cmp);printf("%-34s %12.1f  (min %.1f max %.1f)\n",name,r[7],r[0],r[14]);}while(0)
static unsigned char big[6000];
#define CHECK(x) do{if(!(x)){fprintf(stderr,"fail line %d\n",__LINE__);exit(1);}}while(0)
int main(void){
  unsigned char sk[32],msg[32],sig[64],xpk[32]; memset(sk,7,32);memset(msg,9,32);
  secp256k1_context*c=secp256k1_context_create(SECP256K1_CONTEXT_NONE);
  secp256k1_keypair kp;secp256k1_xonly_pubkey x;
  CHECK(secp256k1_keypair_create(c,&kp,sk));CHECK(secp256k1_keypair_xonly_pub(c,&x,NULL,&kp));
  CHECK(secp256k1_schnorrsig_sign32(c,sig,msg,&kp,NULL));CHECK(secp256k1_xonly_pubkey_serialize(c,xpk,&x));
  BENCH("bip340_verify_with_parse",2000,{secp256k1_xonly_pubkey p;CHECK(secp256k1_xonly_pubkey_parse(c,&p,xpk));CHECK(secp256k1_schnorrsig_verify(c,sig,msg,32,&p));});
  /* libsecp's internal SHA-256 is portable C: the no-SHA-extension case. */
  unsigned char o[32];
  BENCH("sha256_portable_6000B",2000,CHECK(secp256k1_tagged_sha256(c,o,(unsigned char*)"t",1,big,6000)));
  EVP_MD*sha=EVP_MD_fetch(NULL,"SHA256",NULL);OSSL_PROVIDER_load(NULL,"legacy");OSSL_PROVIDER_load(NULL,"default");
  EVP_MD*rmd=EVP_MD_fetch(NULL,"RIPEMD160",NULL);EVP_MD_CTX*m=EVP_MD_CTX_new();unsigned int l;unsigned char d[64];
  int szs[]={64,520,6000};
  for(int i=0;i<3;i++){char n[64];
    sprintf(n,"sha256_hw_%dB",szs[i]);BENCH(n,20000,{EVP_DigestInit_ex2(m,sha,NULL);EVP_DigestUpdate(m,big,szs[i]);EVP_DigestFinal_ex(m,d,&l);});
    if(rmd){sprintf(n,"ripemd160_%dB",szs[i]);BENCH(n,5000,{EVP_DigestInit_ex2(m,rmd,NULL);EVP_DigestUpdate(m,big,szs[i]);EVP_DigestFinal_ex(m,d,&l);});}}
  /* Schnorr's group equation sG - eP on P-521, plus decompression of the key. */
  EC_GROUP*g=EC_GROUP_new_by_curve_name(NID_secp521r1);BN_CTX*b=BN_CTX_new();BIGNUM*sc=BN_new(),*e=BN_new(),*k=BN_new();
  BN_rand_range(k,EC_GROUP_get0_order(g));BN_rand_range(sc,EC_GROUP_get0_order(g));BN_rand_range(e,EC_GROUP_get0_order(g));
  EC_POINT*P=EC_POINT_new(g),*Q=EC_POINT_new(g);CHECK(EC_POINT_mul(g,P,k,NULL,NULL,b));
  unsigned char enc[67];CHECK(EC_POINT_point2oct(g,P,POINT_CONVERSION_COMPRESSED,enc,67,b)==67);
  BENCH("p521_openssl_sG+eP_decompress",200,{CHECK(EC_POINT_oct2point(g,Q,enc,67,b));CHECK(EC_POINT_mul(g,Q,sc,Q,e,b));CHECK(EC_POINT_point2oct(g,Q,POINT_CONVERSION_COMPRESSED,enc+0,67,b)==67);});
  return 0;}
