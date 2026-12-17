#include <algorithm>
#include <chrono>
#include <cstdio>
#include <vector>
// Times OP_ROLL as Bitcoin Core runs it: copy the element, erase it from the
// middle of the stack, push the copy. Also SHA1-free stack shuffles.
using V = std::vector<unsigned char>;
static double now(){return std::chrono::duration<double,std::nano>(std::chrono::steady_clock::now().time_since_epoch()).count();}
template<class F> void run(const char*n,F f){double r[15];for(double&x:r){double t=now();for(int i=0;i<20000;i++)f();x=(now()-t)/20000;}std::sort(r,r+15);printf("%s: %.1f ns (min %.1f max %.1f)\n",n,r[7],r[0],r[14]);}
int main(){
  for(size_t len: {size_t(1),size_t(32)}){
    std::vector<V> st(998,V(len,1));
    auto roll=[&](int n){
      V idx{0xe5,0x03}; st.push_back(idx); asm volatile(""::: "memory"); st.pop_back();
      V v=st.at(st.size()-n-1); st.erase(st.end()-n-1); st.push_back(v); asm volatile(""::: "memory");};
    run(len==1?"ROLL 997 of 1-byte elements":"ROLL 997 of 32-byte elements",[&]{roll(997);});
    run("ROLL 1",[&]{roll(1);});
  }
}
