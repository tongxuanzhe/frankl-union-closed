// Per-residual family problem of the collapse-charging criterion (notes Theorem 10.3, section 12.8)
// for a uniform closure U_{r,k}.  For a family P of positive closed sets with pairwise compatible
// complements (cl(C'^c) not inside C, both ways) define
//   F(P) = sum_{C in P} w(C) - k - sum_{Z in <P> u Rigid(P), 1<=|Z|, w(Z)<0} #{C in P : Z < C} * (-w(Z))/N_Z  (MODE 1)
// where <P> is the intersection closure of P, Rigid(P) the rigid sets (S < C in P with
// |S| + (k - |C|) <= r - 1), and N_Z = #{positive closed C strictly containing Z}.
// value(P) <= F(P) (the minimum in Theorem 10.3 is over families G containing <P> u Rigid(P)), so
// max_P V(P) <= 0 (MODE 0, below) proves Frankl for every lattice with Max-J closure U_{r,k}.
// This program only SEARCHES (simulated annealing) for families with large F: a positive F is
// evidence only; a family with V > 0 and admissible G0 shows hypothesis (c) of Theorem 10.3 fails.
// Usage: family_value_anneal r k seconds seed [MODE] [SEED_SUN]   (SEED_SUN=1: restarts begin at a sunflower) [EKR]  (EKR=1: denominators N*_Z of Lemma 10.6)
#include <bits/stdc++.h>
using namespace std;
int r, k, FULLM;
vector<int> pos;                 // positive closed sets
vector<double> kap;              // kappa(Z) per subset
vector<double> wt;               // w(C) per subset
static inline int pc(int x) { return __builtin_popcount(x); }
bool closedS(int S) { return pc(S) <= r - 1 || S == FULLM; }
int clS(int S) { return closedS(S) ? S : FULLM; }
bool compat(int C, int C2) { return (clS(FULLM & ~C2) & ~C) != 0 && (clS(FULLM & ~C) & ~C2) != 0; }

// V(P) = sum w - k - cost(G0), G0 = {closed S : U_P(S) = S} (contains P and Rigid(P), and is
// intersection-closed because U_P is extensive and monotone).  Every admissible G contains G0, so
// value(P) <= V(P); equality when G0 is admissible (checked exactly by ../family_value_exact.py).
// MODE 0 (default): V(P).  MODE 1: the weaker F(P) of the first version (<P> u Rigid(P) only).
int MODE = 0, SEED_SUN = 0, EKR = 0;
vector<int> closedList;
double evalF(const vector<int>& P) {
    double v = -k;
    for (int C : P) v += wt[C];
    if (MODE == 0) {
        for (int S : closedList) {
            if (kap[S] == 0) continue;
            int u = FULLM;
            for (int C : P) { u &= clS(S | (FULLM & ~C)); if ((S & C) == S) u &= C; if (u == S) {} }
            if (u != S) continue;
            int cnt = 0;
            for (int C : P) if ((C & S) == S && C != S) cnt++;
            v -= cnt * kap[S];
        }
        return v;
    }
    static vector<char> in; in.assign(1 << k, 0);
    vector<int> fam;
    for (int C : P) if (!in[C]) { in[C] = 1; fam.push_back(C); }
    for (size_t i = 0; i < fam.size(); i++)
        for (size_t j = 0; j < i; j++) {
            int Z = fam[i] & fam[j];
            if (Z && !in[Z]) { in[Z] = 1; fam.push_back(Z); }
        }
    for (int C : P)
        for (int S = C; S; S = (S - 1) & C)
            if (S != C && pc(S) + (k - pc(C)) <= r - 1 && !in[S]) { in[S] = 1; fam.push_back(S); }
    for (int Z : fam) {
        if (kap[Z] == 0) continue;
        int cnt = 0;
        for (int C : P) if ((C & Z) == Z && C != Z) cnt++;
        v -= cnt * kap[Z];
    }
    return v;
}

int main(int argc, char** argv) {
    r = atoi(argv[1]); k = atoi(argv[2]); double T = atof(argv[3]); mt19937 rng(atoi(argv[4]));
    FULLM = (1 << k) - 1; if (argc > 5) MODE = atoi(argv[5]);
    if (argc > 6) SEED_SUN = atoi(argv[6]);
    if (argc > 7) EKR = atoi(argv[7]);
    kap.assign(1 << k, 0); wt.assign(1 << k, 0);
    for (int S = 0; S <= FULLM; S++) if (closedS(S)) { wt[S] = 2 * pc(S) - k; if (S != FULLM && 2 * pc(S) > k) pos.push_back(S); }
    for (int Z = 1; Z < FULLM; Z++) {
        if (!closedS(Z) || 2 * pc(Z) >= k) continue;
        int N = 0; for (int C : pos) if ((C & Z) == Z && C != Z) N++;
        if (EKR) {   // Lemma 10.6: N*_Z = sum over positive sizes c > |Z| of the EKR bound for (k-c)-sets in k-|Z| points
            auto bin = [](int n, int m) { double b = 1; if (m < 0 || m > n) return 0.0; for (int i = 0; i < m; i++) b = b * (n - i) / (i + 1); return b; };
            double Ns = 0; int n = k - pc(Z);
            for (int c = 0; c < r; c++) if (2 * c > k && c > pc(Z)) { int s2 = k - c; Ns += (n >= 2 * s2 && s2 >= 1) ? bin(n - 1, s2 - 1) : bin(n, s2); }
            if (N) kap[Z] = (double)(k - 2 * pc(Z)) / Ns;
        } else if (N) kap[Z] = (double)(k - 2 * pc(Z)) / N;
    }
    for (int S = 1; S < FULLM; S++) if (closedS(S)) closedList.push_back(S);
    auto t0 = chrono::steady_clock::now();
    double best = -1e18; vector<int> bestP;
    uniform_real_distribution<double> U(0, 1);
    for (int restart = 0;; restart++) {
        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (el > T) break;
        vector<int> P{pos[rng() % pos.size()]};
        if (SEED_SUN) {                      // start from a sunflower: all top-size sets containing a random core
            int c = 0; for (int C : pos) c = max(c, pc(C));
            int t = c - 1 - (int)(rng() % 3), core = 0;
            vector<int> idx(k); iota(idx.begin(), idx.end(), 0); shuffle(idx.begin(), idx.end(), rng);
            for (int i = 0; i < t; i++) core |= 1 << idx[i];
            P.clear(); for (int C : pos) if (pc(C) == c && (C & core) == core) P.push_back(C);
            if (P.size() > 120) P.resize(120);
        }
        double cur = evalF(P);
        double temp = 1.0;
        for (int it = 0; it < 4000; it++) {
            vector<int> Q = P;
            if ((U(rng) < 0.6 || Q.size() < 2)) {
                int C = pos[rng() % pos.size()];
                if (find(Q.begin(), Q.end(), C) != Q.end()) continue;
                bool ok = true; for (int D : Q) if (!compat(C, D)) { ok = false; break; }
                if (!ok) continue;
                Q.push_back(C);
            } else Q.erase(Q.begin() + rng() % Q.size());
            double v = evalF(Q);
            if (v >= cur || U(rng) < exp((v - cur) / temp)) { P = Q; cur = v; }
            temp *= 0.999;
            if (cur > best) {
                best = cur; bestP = P;
                printf("restart %d it %d: F = %.6f  |P| = %zu\n", restart, it, best, P.size()); fflush(stdout);
            }
        }
    }
    printf("BEST F = %.6f |P| = %zu :", best, bestP.size());
    for (int C : bestP) printf(" %x", C);
    printf("\n");
}
