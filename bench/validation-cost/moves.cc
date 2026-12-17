// Times the opcodes that copy or scan an element and leave the stack as it
// was, with the statements of Bitcoin Core's EvalScript.
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <vector>
using V = std::vector<unsigned char>;
using S = std::vector<V>;
static double now() {
    return std::chrono::duration<double, std::nano>(
        std::chrono::steady_clock::now().time_since_epoch()).count();
}
template <class F> static void run(const char* name, size_t n, F f) {
    double r[15];
    for (double& x : r) {
        double t = now();
        for (int i = 0; i < 100000; i++) { f(); asm volatile("" ::: "memory"); }
        x = (now() - t) / 100000;
    }
    std::sort(r, r + 15);
    printf("%-24s %5zu B %9.1f ns (min %.1f max %.1f)\n", name, n, r[7], r[0], r[14]);
}
__attribute__((noinline)) static bool CastToBool(const V& v) {
    for (size_t i = 0; i < v.size(); i++)
        if (v[i] != 0) return !(i == v.size() - 1 && v[i] == 0x80);
    return false;
}
#define top(i) st.at(st.size() + (i))
int main() {
    for (size_t n : {1, 20, 520, 5778}) {
        S st(8, V(n, 0)), alt;
        st.reserve(1000); alt.reserve(1000);
        run("DUP DROP", n, [&] { V v = top(-1); st.push_back(v); st.pop_back(); });
        run("IFDUP of false", n, [&] { V v = top(-1); if (CastToBool(v)) st.push_back(v); });
        run("2ROT", n, [&] {
            V a = top(-6), b = top(-5);
            st.erase(st.end() - 6, st.end() - 4);
            st.push_back(a); st.push_back(b);
        });
        run("TOALT FROMALT", n, [&] {
            alt.push_back(top(-1)); st.pop_back();
            st.push_back(alt.back()); alt.pop_back();
        });
        run("3DUP 2DROP DROP", n, [&] {
            V a = top(-3), b = top(-2), c = top(-1);
            st.push_back(a); st.push_back(b); st.push_back(c);
            st.pop_back(); st.pop_back(); st.pop_back();
        });
        for (V& v : st) v.back() = 1;
        run("IFDUP VERIFY", n, [&] {
            V v = top(-1); if (CastToBool(v)) st.push_back(v);
            if (CastToBool(top(-1))) st.pop_back();
        });
    }
}
