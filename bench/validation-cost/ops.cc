// Interpreter-style element copy and truth-scan costs.
#include <vector>
#include <cstdio>
#include <algorithm>
#include <chrono>
using V=std::vector<unsigned char>; using C=std::chrono::steady_clock;
__attribute__((noinline)) bool castToBool(const V&v){for(size_t i=0;i<v.size();i++){if(v[i]!=0){if(i==v.size()-1&&v[i]==0x80)return false;return true;}}return false;}
template<class F> double med(int n,F f){std::vector<double>r;for(int k=0;k<15;k++){auto s=C::now();for(int i=0;i<n;i++)f();r.push_back(std::chrono::duration<double,std::nano>(C::now()-s).count()/n);}std::sort(r.begin(),r.end());return r[7];}
int main(){volatile bool sink;for(int n:{20,520,6000}){V z(n,0);z.back()=1;std::vector<V>st;st.reserve(8);
 printf("dup_drop_%dB %.1f ns\n",n,med(200000,[&]{st.push_back(z);asm volatile(""::: "memory");st.pop_back();}));
 printf("cast_bool_%dB %.1f ns\n",n,med(20000,[&]{sink=castToBool(z);}));}}
