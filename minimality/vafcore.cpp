// vafcore: max-weight induced forest for graphs with n <= 64 (bitmask adjacency).
// Search-lane tool only (NOT a verifier). Exact branch and bound with integer
// weights, plus an iterated-local-search heuristic with double weights.
// Build: g++ -O3 -march=native -shared -fPIC -o vafcore.so vafcore.cpp
#include <cstdint>
#include <cstring>
#include <algorithm>
#include <vector>
#include <random>

typedef unsigned long long u64;
static inline int pc(u64 x) { return __builtin_popcountll(x); }
static inline int lsb(u64 x) { return __builtin_ctzll(x); }

// components of G[S] as masks; returns count
static int comps(const u64* adj, u64 S, u64* out) {
    int k = 0;
    while (S) {
        u64 c = S & (~S + 1), fr = c;
        while (fr) {
            u64 nf = 0;
            u64 f = fr;
            while (f) { int v = lsb(f); f &= f - 1; nf |= adj[v]; }
            nf &= S & ~c;
            c |= nf; fr = nf;
        }
        out[k++] = c; S &= ~c;
    }
    return k;
}

static int ncomps(const u64* adj, u64 S) { u64 buf[64]; return comps(adj, S, buf); }

static int nedges(const u64* adj, u64 S) {
    int e = 0; u64 s = S;
    while (s) { int v = lsb(s); s &= s - 1; e += pc(adj[v] & S); }
    return e / 2;
}

extern "C" int is_forest(int n, const u64* adj, u64 S) {
    (void)n; return nedges(adj, S) == pc(S) - ncomps(adj, S);
}

// ---------------------------------------------------------------- exact B&B
struct BB {
    int n; const u64* adj; const long long* w;
    long long best; u64 bestS; long long nodes, nodelimit;
    bool aborted;

    void rec(u64 S, u64 U, long long wS) {
        if (aborted) return;
        if (++nodes > nodelimit) { aborted = true; return; }
        u64 cm[64]; int nc;
        // reductions
        for (;;) {
            bool changed = false;
            nc = comps(adj, S, cm);
            u64 u = U;
            while (u) {
                int v = lsb(u); u &= u - 1;
                u64 nb = adj[v];
                bool bad = false; int dS = 0;
                for (int i = 0; i < nc; i++) {
                    int k = pc(nb & cm[i]);
                    if (k >= 2) { bad = true; break; }
                    dS += k;
                }
                if (bad) { U &= ~(1ULL << v); changed = true; break; }
                int d = dS + pc(nb & U);
                if (d <= 1) {  // never on a cycle: take it
                    U &= ~(1ULL << v); S |= 1ULL << v; wS += w[v]; changed = true; break;
                }
            }
            if (!changed) break;
        }
        long long wU = 0;
        { u64 u = U; while (u) { int v = lsb(u); u &= u - 1; wU += w[v]; } }
        if (wS + wU <= best) return;
        if (!U) { best = wS; bestS = S; return; }
        // degree/cyclomatic knapsack lower bound on removal weight
        u64 A = S | U;
        int mu = nedges(adj, A) - pc(A) + ncomps(adj, A);
        int vs[64], g[64], k = 0; int maxd = -1, bv = -1; long long bw = -1;
        { u64 u = U; while (u) { int v = lsb(u); u &= u - 1;
            int d = pc(adj[v] & A); vs[k] = v; g[k] = d - 1; k++;
            if (d > maxd || (d == maxd && w[v] > bw)) { maxd = d; bv = v; bw = w[v]; } } }
        if (mu > 0) {
            int ord[64]; for (int i = 0; i < k; i++) ord[i] = i;
            std::sort(ord, ord + k, [&](int a, int b) {
                // w[a]/g[a] < w[b]/g[b]
                return (__int128)w[vs[a]] * g[b] < (__int128)w[vs[b]] * g[a]; });
            // fractional knapsack: need total gain >= mu
            int need = mu; double lb = 0;
            for (int i = 0; i < k && need > 0; i++) {
                int j = ord[i]; if (g[j] <= 0) continue;
                if (g[j] <= need) { lb += (double)w[vs[j]]; need -= g[j]; }
                else { lb += (double)w[vs[j]] * need / g[j]; need = 0; }
            }
            // integrality of removal weights: removal >= ceil(lb - eps)
            long long lbi = (long long)(lb - 1e-9); if ((double)lbi < lb - 1e-9) lbi++;
            if (need > 0) return;  // infeasible (cannot happen)
            if (wS + wU - lbi <= best) return;
        }
        int v = bv;
        // include v (allowed: reductions guarantee <=1 nbr per component)
        rec(S | (1ULL << v), U & ~(1ULL << v), wS + w[v]);
        rec(S, U & ~(1ULL << v), wS);
    }
};

// Exact max-weight induced forest. weights >= 0 (int64). init_best: a known
// lower bound (pass -1 for none). Returns best weight; *outS = set (only valid
// if returned value > init_best or init set given). *status: 0 ok, 1 aborted.
extern "C" long long exact_forest(int n, const u64* adj, const long long* w,
                                  long long init_best, u64 init_S,
                                  long long nodelimit, u64* outS, long long* nodes, int* status) {
    BB b; b.n = n; b.adj = adj; b.w = w; b.best = init_best; b.bestS = init_S;
    b.nodes = 0; b.nodelimit = nodelimit > 0 ? nodelimit : (1LL << 62); b.aborted = false;
    u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    // zero-weight vertices can be dropped
    u64 U = 0; for (int v = 0; v < n; v++) if (w[v] > 0) U |= 1ULL << v;
    (void)all;
    b.rec(0, U, 0);
    *outS = b.bestS; *nodes = b.nodes; *status = b.aborted ? 1 : 0;
    return b.best;
}

// ---------------------------------------------------------------- heuristic
struct UF {
    int p[64];
    void init(int n) { for (int i = 0; i < n; i++) p[i] = i; }
    int f(int x) { while (p[x] != x) { p[x] = p[p[x]]; x = p[x]; } return x; }
};

static u64 greedy_fill(int n, const u64* adj, u64 S, const int* order) {
    UF uf; uf.init(n);
    u64 s = S;
    while (s) { int v = lsb(s); s &= s - 1; u64 nb = adj[v] & S & ((1ULL << v) - 1);
        while (nb) { int u = lsb(nb); nb &= nb - 1; uf.p[uf.f(u)] = uf.f(v); } }
    for (int i = 0; i < n; i++) {
        int v = order[i]; if (S >> v & 1) continue;
        u64 nb = adj[v] & S; int roots[64], k = 0; bool ok = true;
        while (nb) { int u = lsb(nb); nb &= nb - 1; int r = uf.f(u);
            for (int j = 0; j < k; j++) if (roots[j] == r) { ok = false; break; }
            if (!ok) break; roots[k++] = r; }
        if (!ok) continue;
        for (int j = 0; j < k; j++) uf.p[roots[j]] = v;
        S |= 1ULL << v;
    }
    return S;
}

// ILS. Returns up to maxout distinct forests (masks) with weight > thresh,
// best first; returns count. If none exceed thresh, returns the best one found
// in out[0] with count 0. outw receives weights.
extern "C" int heur_forest(int n, const u64* adj, const double* w, double thresh,
                           int iters, unsigned seed, int maxout, u64* out, double* outw) {
    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<double> U01(0.0, 1.0);
    int deg[64]; for (int v = 0; v < n; v++) deg[v] = pc(adj[v]);
    auto wt = [&](u64 S) { double s = 0; while (S) { int v = lsb(S); S &= S - 1; s += w[v]; } return s; };
    std::vector<std::pair<double, u64>> found;
    auto record = [&](u64 S, double ws) {
        for (auto& f : found) if (f.second == S) return;
        found.push_back({ws, S});
    };
    int order[64]; double key[64];
    auto mkorder = [&](double noise) {
        for (int v = 0; v < n; v++) { key[v] = -(w[v] / (deg[v] + 1.0)) * (1.0 + noise * (U01(rng) - 0.5)); order[v] = v; }
        std::sort(order, order + n, [&](int a, int b) { return key[a] < key[b]; });
    };
    mkorder(0.0);
    u64 cur = greedy_fill(n, adj, 0, order); double cw = wt(cur);
    u64 best = cur; double bw = cw;
    if (bw > thresh) record(best, bw);
    for (int it = 0; it < iters; it++) {
        // perturb: drop r random vertices of cur (biased to low weight), refill
        u64 S = cur;
        int r = 1 + (int)(U01(rng) * 4);
        for (int j = 0; j < r && S; j++) {
            int c = pc(S), t = (int)(U01(rng) * c); u64 s = S;
            for (int q = 0; q < t; q++) s &= s - 1;
            S &= ~(s & (~s + 1));
        }
        // also force-add a random outside vertex by removing its conflicts:
        u64 outside = ~cur & ((n == 64) ? ~0ULL : ((1ULL << n) - 1));
        if (outside && U01(rng) < 0.7) {
            int c = pc(outside), t = (int)(U01(rng) * c); u64 s = outside;
            for (int q = 0; q < t; q++) s &= s - 1;
            int v = lsb(s);
            // drop random neighbours of v in S until v fits
            u64 nb = adj[v] & S;
            while (pc(nb) > 1) {
                int cc = pc(nb), tt = (int)(U01(rng) * cc); u64 ss = nb;
                for (int q = 0; q < tt; q++) ss &= ss - 1;
                S &= ~(ss & (~ss + 1));
                nb = adj[v] & S;
                if (is_forest(n, adj, S | (1ULL << v))) break;
            }
            if (is_forest(n, adj, S | (1ULL << v))) S |= 1ULL << v;
        }
        mkorder(0.6);
        S = greedy_fill(n, adj, S, order);
        double sw = wt(S);
        if (sw > thresh) record(S, sw);
        if (sw >= cw - 1e-12 || U01(rng) < 0.02) { cur = S; cw = sw; }
        if (sw > bw) { bw = sw; best = S; }
    }
    std::sort(found.begin(), found.end(), [](const std::pair<double,u64>& a, const std::pair<double,u64>& b){ return a.first > b.first; });
    int k = std::min((int)found.size(), maxout);
    if (k == 0) { out[0] = best; outw[0] = bw; return 0; }
    for (int i = 0; i < k; i++) { out[i] = found[i].second; outw[i] = found[i].first; }
    return k;
}
