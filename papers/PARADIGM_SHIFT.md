# Change of direction: from the (TF) programme to the core of Frankl's conjecture

Status labels: **[proof]**, **[literature]** (a published result, with its source), **[analysis]** (a reasoned
diagnosis, not a theorem), **[plan]**.

## 1. Why the (TF) programme is stopped

**The pattern** [analysis]. Notes §§13.17–13.22 attacked the core C through a chain of auxiliary statements:
(F1), (F2), (Q-dense) and N(T) < N(∅). Each was *stronger* than what C needs, and each was refuted at large k:
- (F1) at k = 61;
- (F2) for every k ≥ 137 (Thm 13.50);
- N(T) < N(∅) and (Q-dense) at k = 7639 (Counterexample 13.51).

The last counterexample is not a (TF) violation: the same rule has a sparser set on top. Building stronger
sufficient conditions and refuting them does not converge.

**The decisive point** [proof, §13.4]. Frankl ⇒ (TF), but (TF) is not known to imply Frankl. So C and (TF) can
only ever produce a *counterexample* to Frankl, never a proof. The evidence (every instance computed satisfies
(TF), and every refuted statement was an over-strong auxiliary) points away from a counterexample.

**Decision.** The (TF) programme is frozen. Its results stay as they are, with the statuses on
`STATUS_BOARD.md`. Work moves to the proof frontier of Frankl itself.

**Working rule from now on.** Only work on statements that are *equivalent* to the target, or *necessary* for
it. If a necessary statement is refuted, the target is refuted. If an equivalent statement is proved, the target
is proved. No new intermediate conjecture that is stronger than the target.

## 2. The frontier, verified from the sources (December 2026)

- **Gilmer (2022)** [literature]: the first constant, 0.01, by entropy.
- **(3 − √5)/2 = ψ ≈ 0.38197** [literature]: Alweiss–Huang–Sellke, Chase–Lovett (arXiv 2211.11689), Sawin,
  Pebody.
- **Dependent samples** [literature]:
  - Sawin, Yu (≈ 0.38234);
  - Cambie (arXiv 2212.12500);
  - Liu (conditionally IID couplings, ≈ 0.38271 under numerically verified hypotheses).
- **Jiang (arXiv 2609.08291, Sep 2026)** [literature, computer-assisted]: p ≥ 0.38288525.
  - The paper proves (its Prop. 4.1) that its pointwise method can never exceed
    C* = ½ − (1 − q*)ln(1 + q*)/(2 ln 2) ≈ 0.3828853, where q* solves (1 − q)ln(1 − q) + q ln(1 + q) = 0.
  - It also builds a global coupling P*(A, B) = a(A)a(B)/r(A ∪ B), with r(S) the number of pairs whose union is
    S. This coupling has entropy gain ≥ ln²(2N − 1)/(64 N² ln N) over independent sampling. That gain tends to
    0, so the universal constant does not move.

**So pushing the entropy constant is itself near a proved ceiling (≈ 0.3829).** That is not the core either.

## 3. The exact obstruction

**Approximate families saturate ψ** [literature, Chase–Lovett Thm 1.3 and Example 1.4]. Let
F = {|x| = ψn + n^{2/3}} ∪ {|x| ≥ (1 − ψ)n}. Then:
- F is (1 − o(1))-approximately union-closed, using 1 − ψ = 2ψ − ψ²;
- every element has frequency ψ + o(1);
- the independent-sample entropy argument proves exactly ψ for such families.

So no argument that uses closure only on a (1 − o(1))-fraction of uniformly random pairs can pass ψ.

**What this tells us** [analysis].
- Entropy sees *typical* pairs. Exact union-closure differs from approximate closure only on *atypical* pairs,
  for example two sets of the bottom layer with unusually large overlap.
- In the exact closure of the example, those unions fill every layer between ψn and n. That mass is what pushes
  the frequencies to 1/2.
- The improvements beyond ψ (Sawin → Jiang) work precisely by sampling correlated, hence atypical, pairs. But
  with pointwise couplings they hit C* ≈ 0.3829.
- **A proof of 1/2 must exploit closure on atypical pairs at full strength.**

**An exact reformulation that sees all pairs** [proof]. For a finite family F ≠ {∅}, put
F ∨ F = {A ∪ B : A, B ∈ F}. Then the following are equivalent:
- (a) Frankl's conjecture;
- (b) every finite family F ≠ {∅} with all element frequencies < 1/2 satisfies |F ∨ F| > |F|.

*Proof.*
- (a) ⇒ (b): F ⊆ F ∨ F (take A = B). If |F ∨ F| = |F|, then F ∨ F = F, so F is union-closed, and (a) gives an
  element of frequency ≥ 1/2.
- (b) ⇒ (a): a union-closed F ≠ {∅} has F ∨ F = F, so (b) forbids all frequencies < 1/2. ∎

The entropy method proves the *typical* version: H(X ∪ Y) > H(X) for independent uniform X, Y, once all
frequencies are below ψ. Form (b) is a *support* statement: it counts every union, typical or not. The gap between
"entropy of the union law" and "size of its support" is exactly the gap between ψ and 1/2.

## 4. The core, and the first steps [plan]

**Core.** Prove (b), or a quantitative partial form of it that passes C*. Everything below is either
equivalent to (b) or a necessary step towards it.

**Step 1 — quantify the support–entropy gap on the extremal example.** For the Chase–Lovett families, and for
exact union-closures of their bottom layers, compute:
- |F ∨ F| against e^{H(X ∪ Y)};
- which atypical pairs carry the excess.

This identifies the term an inequality must capture. It is a measurement, not a conjecture.

**Step 2 — a tilted-sampling inequality.** Bound |F ∨ F| from below by sampling pairs from an exponentially
tilted law that weights overlap: (A, B) with probability ∝ e^{λ|A ∩ B|} under uniform marginals (a global
coupling, in the spirit of Jiang §10). Then use |F ∨ F| ≥ e^{H(union law)}. The question is whether the optimal
λ gives an entropy gain of order H(X), not of order 1/N². That would break the pointwise ceiling.

**Step 3 — exact small-case benchmark.** Over all families on n ≤ 5 or 6 points with all frequencies < 1/2,
compute min(|F ∨ F| − |F|). Compare with what Steps 1–2 predict. This is an exact check of (b) in a range where
it is a theorem anyway (Frankl is known for small n). It calibrates the inequality before any claim is made.

**Reuse of the old toolkit.** The fibre/lattice machinery of §§12–13 is kept only where it serves Step 2. In
particular, Cor. 13.6 already connects to the Gilmer–AHS–CL–Sawin theorem.

Sources:
- Jiang, *Entropy bounds and global couplings for union-closed families*, arXiv 2609.08291 (2026).
- Chase, Lovett, *Approximate union closed conjecture*, arXiv 2211.11689 (2022).
- Cambie, *Better bounds for the union-closed sets conjecture using the entropy approach*, arXiv 2212.12500.
- Liu, *Improving the lower bound for the union-closed sets conjecture via conditionally IID coupling*,
  arXiv 2306.08824.
- Yu, *Dimension-free bounds for the union-closed sets conjecture*, Entropy 25 (2023) 767.

## 5. Step 1 results (December 2026)

Program: `computations/cl_support_gap.py` (exact big-integer binomial sums over the
S_n-symmetric family). Cross-checked by direct enumeration of all sets for
(n,k,m) = (10,4,6), (11,4,7), (12,5,7), (12,4,8): all five quantities agree to 10 digits.
Data: `computations/results/cl_support_gap.txt`.

Family: F = L_k ∪ U_{≥m}, with k = (ψ+η)n and m halfway between (1−x)n and (2x−x²)n
(x = k/n), so the cap has exponentially smaller weight than the layer (Chase–Lovett regime).

| η | n | max freq | closed pairs | ln|F|/n | H_ind(A∪B)/n | H_tilt(A∪B)/n | (ln|F∨F|−ln|F|)/n |
|---|---|---|---|---|---|---|---|
| 0.02 | 800 | 0.4027 | 0.9972 | 0.6696 | 0.6511 | 0.6887 | 0.0236 |
| 0.04 | 400 | 0.4228 | 0.9999 | 0.6731 | 0.6356 | 0.6851 | 0.0201 |
| 0.04 | 800 | 0.4225 | 1.0000 (to 4 d.p.) | 0.6766 | 0.6363 | 0.6887 | 0.0165 |

H_tilt: uniform law on pairs of k-sets with a fixed intersection size t, best t.

**[proof/computation] Findings.**
1. On these families every frequency is ≈ 0.40–0.42 < 1/2 and almost all pairs close, yet
   H_ind(A∪B) < ln|F|. So the independent-pair entropy method cannot detect that F is not
   union-closed: this is the Chase–Lovett barrier, seen exactly.
2. The support gap ln|F∨F| − ln|F| is linear in n (about 0.017n–0.024n). The missing
   unions are exponentially many, and are carried by atypical pairs.
3. A one-parameter tilted coupling (condition on |A∩B| = t) gives H(A∪B) > ln|F| with a
   linear margin (0.012n–0.019n). That certifies non-closure. So information about
   atypical pairs is not a lower-order effect in the barrier regime: it is of order n.

**[proof] Limit of any robust certificate.** F = 2^[n] ∖ {[n]} has every frequency
(2^{n−1}−1)/(2^n−1) < 1/2, and F∨F = 2^[n], so ln|F∨F| − ln|F| ≈ 2^{−n}. Thus no inequality
of the form ln|F∨F| − ln|F| ≥ c·n (or ≥ c) can hold under "all frequencies < 1/2" alone. The
gap here is about 2δ, where δ = 1/2 − max frequency ≈ 2^{−n−1}. A proof must therefore have
an exact component near the tight case (power sets) as well as a robust component (the
entropy regime). The tilt certificate covers the robust regime on the barrier families; it
does not cover the exact regime, because on 2^[n] ∖ {[n]} the only certificates are
fine-tuned couplings.

**Consequence for the plan.** Frankl splits into two parts that need different tools:
- (R) the robust part: families far from tight, where order-n atypical-pair information
  exists and a global tilted coupling can capture it;
- (E) the exact part: families with max frequency 1/2 − δ, δ → 0, near power-set-like
  structure.

Step 2 will quantify (R): derive a chain-rule lower bound for H(A∪B) under the tilt
w(A,B) ∝ e^{λ|A∩B|}, and determine whether its pointwise constant exceeds Jiang's C*.
This is a method question, not a new conjecture.

## 6. Step 2: the fully adaptive coupling method (December 2026)

**Where the walls are.** Jiang's ceiling C* ≈ 0.38289 (his Prop. 4.1) is proved only for the
pointwise product reduction (K)–(M): one independent rule and one shared-randomness rule,
with the dependent kernel bounded by a product ψ(x)ψ(y). He states that it "does not exclude
stronger estimates from other entropy arguments or from global couplings". Chase–Lovett's ψ
applies only to independent sampling. So the entropy tool is exhausted only in these two
classes.

**The method.** Fix an element order. Sample A and B coordinate by coordinate. Given the
prefixes a = A_{<i}, b = B_{<i}, draw (A_i, B_i) from any coupling of Bern(x(a)) and
Bern(y(b)), where x(a) is the conditional frequency of element i among members with prefix a.
Then A and B are each uniform on F, and for Z = A ∪ B,
H(Z) ≥ Σ_i H(Z_i | A_{<i}, B_{<i}). Let V(F) be the maximum of the right side over all
adaptive couplings. It is computed exactly by a dynamic programme: each step is concave in
r = P(A_i = B_i = 1) and is solved in closed form (`computations/adaptive_coupling.py`;
symmetric version `adaptive_coupling_sym.py`).

**[proof] Basic facts.**
1. V(F) ≥ ln|F|: take A = B.
2. If F is union-closed then V(F) ≤ H(Z) ≤ ln|F|.
3. Hence the method proves "some frequency ≥ c" exactly when every family with all
   frequencies < c has V(F) > ln|F| for some order. Independent sampling (Gilmer) and
   Jiang's rules are special cases of this method, but their analyses are not.

**[proof] First-order formula.** Start from the diagonal coupling A = B. At a node a
(prefix), with F_{a1} and F_{a0} its two children, move mass ε from (1,1) and from (0,0) to
(1,0) and (0,1). Then
  dV/dε = 2 · P(reach a) · ( W(F_{a1}, F_{a0}) − ln|F_{a1}| ),
where W(P,Q) is the adaptive chain value for A uniform on P and B uniform on Q.
Proof: the union bit gains h′(x) = ln|F_{a0}| − ln|F_{a1}|, and the continuation changes
by 2W(F_{a1},F_{a0}) − ln|F_{a1}| − ln|F_{a0}|. For union-closed F, F_{a1} ∨ F_{a0} ⊆ F_{a1},
so the bracket is ≤ 0. The bracket is therefore exactly the entropy shadow of the local
closure condition F_{a1} ∨ F_{a0} ⊆ F_{a1}.

**[computation] Findings.** Data: `computations/results/adaptive_coupling.txt`.
- **No barrier below 1/2 at small size.** Every family on ≤ 4 points with all frequencies
  < 1/2 has V(F) > ln|F|; this was checked exhaustively, over all 2303 such families on
  4 points. Already the root first-order gain is positive for some e. The minimum of
  max_e [W(F_e, F_ē) − ln|F_e|] is attained at 2^[n] ∖ {[n]}, with value ln(2^{n−1}/(2^{n−1}−1)).
  Annealing on 5 points found no failure (smallest gain 0.0129).
- **The exact regime is seen.** On 2^[n] ∖ {[n]}, V − ln|F| is about 0.88·2^{−n}, close to the
  full support gap ln(2^n/(2^n−1)). Independent sampling is negative by order n.
- **The barrier regime is seen.** On Chase–Lovett families V − ln|F| is linear in n, while
  independent sampling is negative.
- **The method is not complete.** For example, {{a},{b}} is not union-closed but has
  V = ln|F|. Its maximum frequency is exactly 1/2, so this does not affect the
  frequency question.
- A tested strengthening, (S): "every family has e with W(F_e, F_ē) ≥ ln|F_ē|", is
  **false**: F = {∅, {0}, {1}, {2}, {0,1,2}}. Recorded, not pursued.

**Status.** Unlike the independent rule (wall at ψ) and the pointwise rule (wall at C*), no
wall below 1/2 has been found for the adaptive method. The open core is therefore a single
analytic task, with no new auxiliary conjecture:

> (M) lower-bound V(F) − ln|F| from frequency information alone, for families with all
> frequencies < c, for some c > C*.

Any c > C* would be a new record for Frankl; c = 1/2 would prove it. The natural first
target is the root first-order bracket W(F_e, F_ē) − ln|F_e|, which already sufficed in
every family checked.

## 7. Step 2, continued: what an analytic proof of (M) must contain

Data: `computations/results/adaptive_coupling.txt` (§7 block).

**[computation] An explicit rule suffices on all data.** The greedy rule maximises the local
union entropy at each step: r = clamp(x+y−½) to [max(0,x+y−1), min(x,y)]. It gives a strict
gain on all 2303 families on 4 points with all frequencies < ½. It also captures about 85%
of the optimal gain on 2^[n] ∖ {[n]} (n ≤ 40) and about 90% on Chase–Lovett families.
For this rule,
  V_G(F) − ln|F| = Σ_i E[d(x_i, y_i)],  d(x,y) = h(clamp(½; max(x,y), min(1,x+y))) − (h(x)+h(y))/2,
with the expectation taken along the coupled process [proof: both marginals stay uniform].
On the diagonal, d(q,q) ≥ 0 for every q. That is the configuration behind Jiang's ceiling, and
it does not hurt here. d < 0 only when one frequency exceeds ½ and the other is nearer ½.
On the data, every negative event is a forced bit (x = 1 or y = 1) on an off-diagonal pair,
costing −h(y)/2. The worst ratio of negative to positive mass is 0.59 (4 points).

**Consequence.** No pointwise (worst-case joint law) analysis of this kernel can work. At
(x, 1) the loss −h(x)/2 is unavoidable, and this is the same boundary that forces Jiang's
independent component. The negative mass is created only after a split, and the coupling
decides to split knowing the future. A proof must therefore account at the split itself,
which is exactly the first-order bracket of §6.

**[computation] Two natural shortcuts fail.**
- Split once, then sample independently: this fails on 19 of 2303 families, including
  2^[n] ∖ {[n]}. The exact regime needs A ≈ B after the split; the robust regime needs
  independence.
- A two-family baseline W(P,Q) ≥ min(ln|P|, ln|Q|) is false, already in support form:
  P = {{0},{0,1}}, Q = {{1},{0,1}}. So the bracket cannot be bounded from the pair
  (F_{a1}, F_{a0}) alone. The global frequency hypothesis must enter.

**The core, in its sharpest form found so far.** For an element e with frequency p_e,
  W(F_e, F_ē) − ln|F_e| = ln((1−p_e)/p_e) − ℓ_e,  ℓ_e := ln|F_ē| − W(F_e, F_ē) ≥ 0,
where ℓ_e is the information lost (in chain-rule nats) when a uniform member of F_ē is
joined with an optimally coupled member of F_e.
- **Union-closed families.** F_ē ∨ F_e ⊆ F_e forces ℓ_e ≥ ln((1−p_e)/p_e) for every e.
- **Frankl.** The first-order route needs one e whose union loss is smaller than its
  frequency deficit ln((1−p_e)/p_e).
- **Injection.** ℓ_e = 0 is the classical case of an injection B ↦ A ∪ B from F_ē into
  F_e. ℓ_e is its entropy relaxation: the injection may fail, by less than
  ln((1−p_e)/p_e) nats on average.

On all 2303 four-point families with all frequencies < ½, this first-order criterion
already holds (§6). Proving it in general, with the frequency hypothesis used globally
(over all e at once), is the open core. No new auxiliary conjecture is introduced.

## 8. The exact power of the method: Frankl on the zero set 𝒵

Let 𝒵 be the set of families F (|F| ≥ 2) with V(F) = ln|F| for every element order: the
families on which the adaptive method gains nothing. Every union-closed family lies in 𝒵
(§6). Hence:

> **[proof]** The adaptive method proves "some frequency ≥ c" iff every family in 𝒵 has an
> element of frequency ≥ c. In particular, "Frankl on 𝒵" implies Frankl.

**[proof] Theorem 8.1 (the method contains the current record).** Every family F with
|F| ≥ 2 and all frequencies < c₀ = 0.38288525 has V(F) > ln|F|. Hence every member of 𝒵 has
an element of frequency ≥ c₀.

*Proof.* Take Jiang's two rules (arXiv 2609.08291, §3.2–3.3):
- the independent rule;
- the shared-randomness rule, which uses fresh shared U_i and independent local bits with
  zero probabilities Q_{U_i}(S), Q_{U_i}(T).

**Step 1: both rules are adaptive couplings.** Fix the two prefixes. U_i is fresh, so the
conditional law of (X_i, Y_i) does not depend on the past shared history. It is a 2×2
coupling whose marginals are the native conditional frequencies, because E_U Q_U(x) = x.
So the whole process has the law of an adaptive coupling in the sense of §6.

**Step 2: Jiang bounds exactly our chain terms.** His inequalities (9) and (13) bound
H(Z_i | X_{<i}, Y_{<i}), which is the term summed in V(F). By (12)–(13) and the integrated
inequality (M),
  max over the two rules of Σ_i H(Z_i | prefixes) ≥ w₀·(rule 0) + w₄·(rule 4)
  ≥ Σ_i ((1−p_i)/m) H(X_i | X_{<i}).

**Step 3: the strict inequality.** If every p_i < 1−m = c₀, then each coefficient
(1−p_i)/m exceeds 1. The terms H(X_i | X_{<i}) are nonnegative and sum to ln|F| > 0, so the
right side is strictly greater than ln|F|.

**Step 4: no union-closure is used.** Union-closure enters Jiang's proof only through the
final step H(Z) ≤ ln N. ∎

**[computation] Beyond the record, at small size.**
- On n ≤ 4, the method implies Reimer's average-size theorem. All 1847 four-point families
  below Reimer's bound have a strict gain. Reimer's proof (compression) is global, and no
  pointwise inequality gives it.
- On n ≤ 4, Frankl holds on 𝒵, sharply. The non-union-closed members of 𝒵 are:
  - 3 points: 12 isomorphism classes;
  - 4 points: 305 isomorphism classes.

  In both cases the smallest maximum frequency is exactly ½. Examples at ½:
  {{0},{1,2,3}}, {∅,{0,1},{0,2},{1,2}}, {{0},{1},{2},{0,1,2}}. So 𝒵 has more equality
  cases than union-closed families do.
- **Mechanism at the equality cases.** At a coordinate with x = ½ exactly, the split gain
  h′(½) = 0 vanishes, and the chain conditioning then reveals both samples. With x < ½ the
  split gain ln((1−x)/x) is strictly positive.

**Where this leaves the core.** The method is provably at least as strong as the best known
result (Thm 8.1). No wall below ½ has been found, and at small size its power is exactly ½.
𝒵 is an entropic relaxation of union-closedness. It is defined by the potential
W(a,b) on pairs of trie nodes, with W(a,a) = ln|F_a| and the Bellman inequalities. It is
also hereditary under links (fix some coordinates; recurse inside that subtree), just as
union-closed families are.

The open problem is "Frankl on 𝒵". By the first-order condition at the root, it would
follow from:

> (R) if W(F_e, F_ē) ≤ ln|F_e| for every element e, then some p_e ≥ ½.

(R) holds on all families with n ≤ 4.

## 9. Where exactly the missing inequality sits

Data: `computations/results/adaptive_coupling.txt` (§9 block), `computations/ot_reduction.py`.

**[computation] With Jiang's demand form, a worst-case analysis of adaptive couplings is useless.** *(Scope corrected later; see §11: this holds for the demand (E x)(E h)/m imposed on every P. With the restricted demand E h, imposed only on laws whose mean frequency is below c, Sawin's mixture of independent sampling with exactly this greedy kernel under the worst symmetric joint law gives 0.38234 > ψ, as evaluated by Yu and Cambie.)* Under any coupling,
(S_i, T_i) is a self-coupling of the law P_i of the native conditional frequency. So the
greedy chain term is at least the optimal-transport minimum OT_g(P_i) over self-couplings.
Mixing this bound with independent sampling makes the constant strictly worse at every
positive weight: c = 0.382 (w=0), 0.349 (0.05), 0.273 (0.15), 0.117 (0.30), none for w ≥ ½.
The minimizing transport pairs a forced-present atom (x = 0, union bit surely 1) with an
uncertain one. This is the same forced-bit loss seen on the data in §7.

**[proof, elementary] The two classes of couplings.**
- *Separable couplings.* Each sample's next bit depends only on its own prefix, shared
  randomness and private randomness. Jiang's rules are of this type. Given the shared
  history, the two prefixes are then i.i.d. For any kernel with a positive-semidefinite
  minorant Σλ_jφ_j(x)φ_j(y), this gives E ≥ Σλ_j(Eφ_j)²: the variance trick of
  Jiang (12). This is the only known way to control the joint law of (S,T). Jiang proves the
  ceiling C* for every finite such minorant.
- *Non-separable couplings.* The local coupling depends on both prefixes; the greedy and
  optimal rules are of this type. They are where the extra power lives: power exactly ½ on
  n ≤ 4 (§8), and order-n gains on the barrier families (§6). The price is that the prefixes
  stop being conditionally independent, so the variance trick is lost. Antithetic use of
  shared randomness also gives conditional independence, but with different conditional
  laws, so E[f(V)f(V′)] can be negative.

**Conclusion (precise location of the core).** Between C* and ½, Frankl's proof through
entropy needs exactly one new ingredient:

> an averaging inequality that lower-bounds E[K(S,T)] for the joint law of the two
> conditional-frequency processes produced by a *non-separable* adaptive coupling, using
> that the coupling designer (not an adversary) chooses it.

Worst-case transport (above) and conditional-i.i.d. structure (Jiang) are the two known
substitutes. The first has a wall below ψ, the second at C*. The exact DP shows the
designer's choice has power ½ at small size, so the missing inequality is not ruled out by
any computation done so far. The first-order bracket of §6 (decide a split with knowledge
of W(F_{a1}, F_{a0})) is the form in which the designer's foresight enters.

## 10. Theorem: the whole conditionally-i.i.d. route is capped at C*

Jiang's Prop. 4.1 caps his reduction (K)–(M), with product minorants ψ(x)ψ(y) or finite
sums of them. One natural way around it is to add terms f(x) + f(y): their expectation is
2E f under any coupling, so they could add first-order terms at the boundary. Numerically
this changes nothing (`computations/sdp_reduction.py`, SDP over the whole minorant cone,
ten sharing profiles: identical constants). The reason is the following theorem.

**Setting.** Rule 0 is independent sampling. Rules j ≥ 1 are any separable shared-randomness
rules: each sample's next bit depends only on its own prefix, shared randomness and private
randomness. Their union kernels are K_j(x,y); x is the zero-probability. Given the shared
history, the two prefixes are i.i.d., so the joint law of (S,T) is a mixture ∫μ_v⊗μ_v dρ(v).
Suppose a minorant G ≤ Σ_{j≥1} w_j K_j is used through the variance trick
E[G(S,T)] ≥ E_{P⊗P}[G], and the reduction requires, for every law P of x,

  w₀ E_{P⊗P} h(ST) + E_{P⊗P} G(S,T) ≥ (E_P x)(E_P h(x)) / m.        (∗)

**Lemma 10.0 (which minorants are admissible).** E_{mixture}[G] ≥ E_{P⊗P}[G] holds for every
conditionally i.i.d. law iff Q(μ) = ∬G dμ dμ is convex. That is, iff
∬G dν dν ≥ 0 for every signed ν of total mass 0, i.e. G is conditionally positive
definite (CPD). Equivalently (Schoenberg), G(x,y) = ⟨Ψ(x),Ψ(y)⟩ + f(x) + f(y).
Proof: Jensen in one direction; a two-component mixture in the other. ∎

**Theorem 10.1.** Every reduction (∗) with a CPD minorant G has 1 − m ≤ C* ≈ 0.3828853.

*Proof.* Two boundary facts hold for any rule:
- if x = 0, the element is surely present in that branch, so the union bit is surely 1:
  K_j(0,y) = 0, and also h(0·y) = 0;
- K_j(1,1) = 0.

**Step 1: G(0,·) ≡ 0.** Take P = (1−t)δ₀ + tδ_y. The right side of (∗) is O(t²). The order-1
term of the left side is G(0,0) ≥ 0, and the order-t term is 2t·G(0,y) ≥ 0. Together with
G ≤ Σ w_j K_j, which vanishes on the row x = 0, this forces G(0,·) ≡ 0.

**Step 2: G is PSD.** For a CPD kernel, G(x,y) − G(x,0) − G(0,y) + G(0,0) is PSD (Schoenberg,
base point 0). By Step 1 this expression equals G itself.

**Step 3: G(·,1) ≡ 0.** G(1,1) ≤ 0 and G is PSD, so G(x,1)² ≤ G(x,x)G(1,1) ≤ 0.

**Step 4: the boundary condition.** Take P = (1−t)δ₁ + tδ_q with t → 0. At order t, (∗) gives
2w₀ h(q) ≥ h(q)/m, so m·w₀ ≥ ½.

**Step 5: the diagonal.** Take P = δ_q. Then w₀h(q²) + G(q,q) ≥ q h(q)/m, with
G(q,q) ≤ (1−w₀) ln 2. Hence
  q h(q) ≤ m ln 2 − m w₀ (ln 2 − h(q²)) ≤ m ln 2 − ½(ln 2 − h(q²)),
that is, 1 − m ≤ ½ − (q h(q) − ½h(q²))/ln 2 for every q. Maximising over q gives
exactly Jiang's C*. ∎

**Meaning.** *(Scope: the demand (E x)(E h)/m imposed on every law P, as in (∗). The restricted demand of Sawin, Yu, Cambie and Liu is not covered; see §11.)* Any entropy argument of the following form is capped at C* ≈ 0.38289:
- any number of separable (shared-randomness) rules, plus independent sampling;
- any minorant for which "condition on the shared history, then Jensen" works;
- the requirement checked per coordinate against the product law.

The cap is a theorem, not a failure of choosing functions. This extends Jiang's Prop. 4.1
from finite product minorants to the full admissible (CPD) class and to arbitrarily many
rules. It answers the question "is the old tool exhausted" for this whole family: yes.

**What is left.** A proof of a constant above C* by entropy must leave this family. It must
either
(a) use non-separable couplings, where the local coupling sees both prefixes (§§6–9: the
    adaptive method has power ½ at small size); or
(b) bound E[K(S,T)] for separable rules by something that is not a CPD minorant, using
    the specific structure of the conditional-frequency processes rather than a
    worst-case mixture.

## 11. The restricted demand: the whole separable family stops near 0.384

**Setting.** Sawin, Yu, Cambie and Liu do not use Jiang's demand (E x)(E h)/m on every law.
They use the *restricted demand*:
  w₀ E_{P⊗P} h(ST) + E_{P⊗P} G ≥ E_P h(x),
imposed only on laws P whose mean frequency is below c. Theorem 10.1 does not cover this
form. Its Step 1 uses laws concentrated at x = 0, which have frequency near 1 and are
therefore exempt. So the question is whether the restricted form, combined with
Jiang-type shared kernels, passes C*.

**[computation] Answer: at most marginally, and the whole family is capped near 0.384.**
Data: `computations/results/adaptive_coupling.txt` (§11 block); programs
`computations/restricted_*.py`. Two methods were used, which bound the truth from opposite
sides:
- *Cutting planes*: an over-estimate, since only grid-supported laws are checked;
- *Certificates*: R = PSD + entrywise-nonnegative, with quadratic mean multipliers. These
  are sound for the grid problem and conservative.

Results:
- **Jiang-type kernels.** With a 4-knot search over the sharing profile a(x), the
  certificates give 0.38290 at n = 31, against 0.38200 for independent sampling (the true
  value is ψ = 0.381966). So the restricted form reproduces C* ≈ 0.38289 to within
  discretisation error, with no margin that survives refinement. Cutting planes at
  a = ½ give 0.3833 (n = 31, up to 3 atoms), an over-estimate.
- **Optimistic ceiling.** Replace the shared kernel by the pointwise maximum g. No union bit
  can have more entropy than g, so this bounds every separable rule. With PSD minorants
  and 2-atom laws the restricted constant is at most about 0.384 (0.38398 at n = 21,
  itself an over-estimate).

**Conclusion.** Combining §§10–11:
- independent sampling plus any separable shared-randomness rules, analysed coordinate by
  coordinate with any admissible minorant, under either demand form, cannot get past
  roughly 0.384;
- Jiang's demand form is capped at C* (Theorem 10.1, proved);
- the restricted form is capped near 0.384 (computation, not proved).

The distance from there to ½ is not a matter of better functions. Separability itself is
the obstruction. The only entropy route to ½ left open by everything computed here is the
non-separable (designer-chosen) coupling of §§6–8. Its power is exactly ½ at small size,
but it currently has no averaging inequality.
