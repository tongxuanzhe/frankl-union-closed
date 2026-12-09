# The pair-sum strengthening MK3 of Frankl's conjecture: exact strength, elementary facts, and exhaustive verification on small lattices

**Status of this note.** This note does **not** prove Frankl's union-closed
sets conjecture. That conjecture remains open. The note contains:

* exact statements;
* complete paper proofs of a few elementary propositions (§2–§3);
* a proof that MK3 restricted to lattices of the form K × 2 *is* Frankl's
  conjecture for K (§3, Theorem 3.2), which fixes how strong MK3 is;
* a complement criterion (Prop. 2.9) and an injection lemma (Lemma 2.13).
  They yield MaxJ-MK3, hence MK3 and Frankl, for every lattice with at most
  six maximal join-irreducibles (Cor. 2.10, 2.11, Theorems 2.12, 2.14). The
  case of five needs one small exhaustive computation. The case of six needs
  a larger classification plus exact LP certificates;
* a global theory of fibre vectors (§13): fibre products, the tensor-power trick, an amplification
  theorem turning one bad lattice into infinitely many counterexamples, and the top-fibre conjecture H1
  (refuted in §13.11 by a projective-plane lattice with n = 7,721; the tropical problem (TF) stays open;
  §13.12 proves that a (TF) violation needs a closure without extreme points and, in the hub model, small
  blocks, and reports searches that found none; §13.14 reduces (TF) for hub designs with a hub-transitive symmetry
  group to one open inequality, and proves it for at most 16 atoms; §13.17 settles the first in-window cases, 17 and 19
  hubs with private atoms, and locates the equality cases of the remaining quantitative lemma);
* exhaustive computer verification of MK3 (and of a stronger variant) for all
  small lattices (§4), with the programs in `computations/`;
* conjectures suggested by the data (§5), and strengthenings that are false (§6).

Grades used below: **[proof]** a complete paper proof is given here;
**[computation]** an exhaustive finite check, reproducible with the programs and
cross-validated as described in `computations/README.md`; **[conjecture]**
open.

---

## 1. Statements

Let L be a finite lattice, n = |L|, and J = J(L) its set of join-irreducible
elements (elements with exactly one lower cover). For a ∈ L write
↑a = {x ∈ L : x ≥ a}.

**Frankl's conjecture, lattice form.** If n ≥ 2, then some u ∈ J has |↑u| ≤ n/2.

This is equivalent to the union-closed sets conjecture. Given L, the family
F_L = { J ∖ ↓a : a ∈ L } is union-closed. It contains ∅ (from a = ⊤), and
|F_L| = n because a = ⋁(J ∩ ↓a). An element u ∈ J lies in exactly n − |↑u| of
its members. Conversely, every finite union-closed family is, after merging
twins and deleting reducible elements, of the form F_L.

**MK3 (pair-sum Frankl).** If |J| ≥ 2 (equivalently n ≥ 3), then there are
distinct u, v ∈ J with

    |↑u| + |↑v| ≤ n.

*Family form.* In a reduced union-closed family F there are distinct elements
x ≠ y with |F_x| + |F_y| ≥ |F|. Equivalently (Prop. 2.1), at least as many
members contain both x and y as contain neither.

**MaxJ-MK3** (a strictly stronger form). If ⊤ ∉ J, then there are distinct
**maximal** elements u, v of the poset (J, ≤) with |↑u| + |↑v| ≤ n.

MK3 ⇒ Frankl is immediate: min(|↑u|, |↑v|) ≤ n/2. If ⊤ ∈ J, then ⊤ is the
unique maximal join-irreducible, and MK3 holds by Cor. 2.3. So MaxJ-MK3 ⇒ MK3.

---

## 2. Elementary facts  [proof]

For distinct u, v ∈ J put N(u,v) = L ∖ (↑u ∪ ↑v), the elements above neither.

**Proposition 2.1 (exact identity).** For distinct u, v ∈ J,

    |↑u| + |↑v| − n  =  |↑(u ∨ v)| − |N(u,v)|.

*Proof.* ↑u ∩ ↑v = ↑(u ∨ v), so |↑u ∪ ↑v| = |↑u| + |↑v| − |↑(u∨v)|.
Also n = |↑u ∪ ↑v| + |N(u,v)|. ∎

So MK3 asks for a pair with |↑(u∨v)| ≤ |N(u,v)|. In family language this is
|F_{xy}| ≥ |F_{x̄ȳ}|. For a 2-set {x,y} ∈ F, the map S ↦ S ∪ {x,y} injects
F_{x̄ȳ} into F_{xy}, which is the classical 2-set argument.

**Proposition 2.2 (joins to the top).** If distinct u, v ∈ J satisfy
u ∨ v = ⊤, then |↑u| + |↑v| ≤ n + 1 − |N(u,v)| ≤ n.

*Proof.* |↑(u∨v)| = 1, and ⊥ ∈ N(u,v) because u, v ≠ ⊥. Apply 2.1. ∎

**Corollary 2.3.** MK3 holds for L (n ≥ 3) in each of these cases:
(a) ⊤ ∈ J; (b) J has exactly two maximal elements; (c) some two maximal
join-irreducibles join to ⊤.
In a counterexample to MK3, every two join-irreducibles lie below a common
coatom, and J has at least three maximal elements.

*Proof.* (a) Pair ⊤ with any other v ∈ J. (b),(c): ⋁ Max(J) = ⊤ because every
join-irreducible lies below a maximal one and ⊤ = ⋁J, so in (b) the two
maximal elements join to ⊤. Apply 2.2. For the last sentence: if u ∨ v < ⊤,
then u ∨ v lies below some coatom. ∎

**Proposition 2.4 (deleting a join-irreducible).** If u ∈ J(L), then L ∖ {u}
with the induced order is a lattice. For v ∈ J(L) ∖ {u}, the size of ↑v drops
by one if v < u and is unchanged otherwise.

*Proof.* Let x, y ∈ L ∖ {u}. Their join x ∨ y in L is not u, since otherwise u
would be the join of two strictly smaller elements. So L ∖ {u} is closed under
∨ and contains ⊥. A finite join-semilattice with a least element is a lattice.
The second sentence is clear. ∎

**Proposition 2.5 (glued sums / upper intervals).** Let c ∈ L and K = [c, ⊤].
Suppose every join-irreducible of K is join-irreducible in L. If |J(K)| ≥ 2
and K satisfies MK3, then L satisfies MK3. In particular, if
L = L₁ ⊕ L₂ is a glued sum (top of L₁ identified with bottom of L₂, |L₂| ≥ 2),
then L satisfies MK3 whenever L₂ does or |L₂| = 2.

*Proof.* For x ∈ K, ↑x is the same in K and in L, and |K| ≤ |L|.
In a glued sum, take c to be the glued element. Every element of L₁ lies below
every element of L₂ ∖ {c}, so lower covers in L₂ are unchanged. If |L₂| = 2,
then ⊤ ∈ J(L), and Cor. 2.3(a) applies. ∎

**Proposition 2.6 (distributive lattices).** Every finite distributive lattice
with |J| ≥ 2 satisfies MaxJ-MK3, and hence MK3.

*Proof.* Write L ≅ O(P), the down-sets of P = J. If P has a unique maximal
element, then ⊤ ∈ J and Cor. 2.3 applies. Otherwise let p ≠ q be maximal in P.
Then D ↦ D ∖ {p, q} injects {D : p, q ∈ D} into {D : p, q ∉ D}. Apply 2.1. ∎

**Proposition 2.7 (extension lemma; basis of the enumerator).** Let P be a
finite lattice, p ∈ P, and U an up-set of P with U ⊆ ↑p ∖ {p}. Suppose

 (★) for every x ∈ P with x ≰ p, the set U ∩ ↑x is non-empty and has a least
     element;

and suppose U = ∅ only when p = ⊤_P. Add a new element u with ↓u ∖ {u} = ↓p
and ↑u ∖ {u} = U. The result is a lattice L in which u is join-irreducible
with lower cover p, and L ∖ {u} = P. Conversely, every pair (L, u) with
u ∈ J(L) arises this way from P = L ∖ {u}, p = the lower cover of u, and
U = ↑u ∖ {u}.

*Proof.* Transitivity: if x ≤ u ≤ y with x, y ∈ P, then x ≤ p < y. The bottom
of P stays the bottom. Two elements of P keep their P-join, because the only new
upper bound u appears only when both are ≤ p, and then their P-join is ≤ p < u.
If x ≤ p, then u ∨ x = u. If x ≰ p, then the upper bounds of {u, x} are exactly
U ∩ ↑x, which has a least element by (★). So L is a finite join-semilattice with
⊥, hence a lattice, and u has the single lower cover p.

Conversely, let u ∈ J(L) have lower cover p. Then every x < u satisfies x ≤ p.
P = L ∖ {u} is a lattice by 2.4, and U = ↑u ∖ {u} ⊆ ↑p ∖ {p} is an up-set. For
x ≰ p we have x ≰ u, so u ∨ x is the least element of U ∩ ↑x. If U = ∅, then u
is maximal, so u = ⊤_L. In that case every x ∈ P is < u, hence ≤ p, so
p = ⊤_P. ∎

**Proposition 2.8 (height ≤ 3).** Every finite lattice of height at most 3
with n ≥ 3 satisfies MaxJ-MK3, and hence MK3.

*Proof.* If ⊤ ∈ J, apply Cor. 2.3(a). Height 1 is impossible for n ≥ 3.
Height 2 means L = M_k with k ≥ 2 atoms, and any two atoms join to ⊤. So
assume height 3 and ⊤ ∉ J.

If some atom a is also a coatom, then a ∨ b = ⊤ for every other atom b. So
assume no atom is a coatom. Then every element other than ⊥ and ⊤ is an atom
(rank 1) or a coatom of rank 2, and every coatom lies above at least one atom.

Suppose the set C_J of join-irreducible coatoms is non-empty. Each c ∈ C_J
covers exactly one atom. Let A₀ be the set of atoms below no element of C_J.
Then Max(J) = C_J ∪ A₀, and it suffices to find two elements of Max(J) whose
join is ⊤ (Cor. 2.3(c)).

* If |C_J| ≥ 2, any two distinct coatoms join to ⊤.
* If C_J = {c}, let a be the unique atom covered by c. If a were the only atom,
  every coatom would lie above a alone and so be join-irreducible. Then c would
  be the only coatom, and ⊤ ∈ J. So there is an atom b ≠ a. Since b ≰ c and c
  is the only join-irreducible coatom, b ∈ A₀, and c ∨ b = ⊤.

So assume every coatom covers at least two atoms. Then J = A (the atoms).
Two atoms with no common coatom join to ⊤, and Prop. 2.2 applies. So assume
every pair of atoms lies below a common coatom. That coatom is unique, since
otherwise the pair would have no least upper bound. Hence (A, C), with
incidence ≤, is a finite linear space: every two points lie on exactly one
line, and every line has at least two points.

Write r(a) for the number of lines through a. Then |↑a| = 2 + r(a) and
n = 2 + |A| + |C|. Distinct lines through a meet only in a, and each contains
another point, so r(a) ≤ |A| − 1.

If there is only one line, then ⊤ covers only that coatom, so ⊤ ∈ J, which was
excluded. Otherwise the de Bruijn–Erdős theorem gives |C| ≥ |A|. So for
**any** two atoms a ≠ b,

    |↑a| + |↑b| = 4 + r(a) + r(b) ≤ 2|A| + 2 ≤ |A| + |C| + 2 = n.

Atoms are the maximal join-irreducibles here. ∎

(Frankl, and hence this case of MK3, for small heights is presumably known.
The point here is a complete self-contained argument for the pair version.)

**Proposition 2.9 (complement criterion).** Let u ≠ v in J, c = u ∨ v, and

    e = e(u,v) := ⋁ (J ∖ ↓c)        (e = ⊥ if J ⊆ ↓c).

If e ≱ u and e ≱ v, then |↑(u∨v)| ≤ |↓e| ≤ |N(u,v)|, and therefore
|↑u| + |↑v| ≤ n.

*Proof.* For a ≥ c, put β(a) = ⋁{x ∈ J : x ≤ a, x ≰ c} ≤ e. Every
join-irreducible below a lies below c or below β(a), and a = ⋁(J ∩ ↓a). Hence
c ∨ β(a) = a, so β is injective on ↑c, with values in ↓e. Since e ≱ u and
e ≱ v, the down-set ↓e lies inside the down-set N(u,v). Apply Prop. 2.1. ∎

**Corollary 2.10 (at most three maximal join-irreducibles).** If J has
exactly three maximal elements m₁, m₂, m₃, then **every** pair m_i, m_j
satisfies |↑m_i| + |↑m_j| ≤ n. Together with Cor. 2.3, MaxJ-MK3 (and so MK3)
holds for every finite lattice with |Max(J)| ≤ 3.

*Proof.* Let {i, j, k} = {1, 2, 3}. Every join-irreducible lies below some
m_l, and those below m_i or m_j lie below m_i ∨ m_j. So J ∖ ↓(m_i ∨ m_j) ⊆ ↓m_k,
and e(m_i, m_j) ≤ m_k. Distinct maximal join-irreducibles are incomparable,
so e ≱ m_i and e ≱ m_j. Apply 2.9. ∎

**Corollary 2.11 (at most four maximal join-irreducibles).** MaxJ-MK3 (and
so MK3) holds for every finite lattice with |Max(J)| ≤ 4.

*Proof.* Let Max(J) = {m₁, …, m_k}. For S ⊆ [k] put m_S = ⋁_{s∈S} m_s
(m_∅ = ⊥) and cl(S) = {l : m_l ≤ m_S}. Singletons are closed, because the m_l
are pairwise incomparable.

For i ≠ j let T = [k] ∖ cl({i,j}). A join-irreducible not below m_i ∨ m_j lies
below some m_l with l ∉ cl({i,j}). So e(m_i, m_j) ≤ m_T. Hence, by Prop. 2.9,
the pair (m_i, m_j) is an MK3 pair as soon as i, j ∉ cl(T).

The cases k ≤ 3 are Cor. 2.3 and 2.10. Let k = 4.

* If some pair has |cl({i,j})| ≥ 3, then |T| ≤ 1. So cl(T) = T, which does
  not contain i or j.
* Otherwise cl({i,j}) = {i,j} for every pair. Take any pair. T is the other
  pair, so cl(T) = T, which does not contain i or j. ∎

*Limit of the method.* For k = 5 the closure on Max(J) can be the uniform
matroid U₃,₅, where every three points span everything. Then i ∈ cl(T) for
every pair, and the criterion gives nothing. In the lattice of flats of U₃,₅
(17 elements), MaxJ-MK3 still holds by counting (|↑p| = 6 for each point, and
6 + 6 ≤ 17).

*Exact reduction for k = 5* (computation, `computations/bad_closures.py`).
Among all closure spaces on 5 points in which ∅ and the singletons are
closed, the T-criterion fails for every pair in exactly two, up to
isomorphism:

* (a) the uniform matroid U₃,₅: all pairs closed, any three points span;
* (b) U₃,₅ with one additional closed 4-point set.

On 4 points there are none, in agreement with Cor. 2.11. Both exceptional
configurations yield to averaging over pairs.

**Theorem 2.12 (five maximal join-irreducibles; computer-assisted in one
step).** MaxJ-MK3 (and so MK3 and Frankl) holds for every finite lattice with
|Max(J)| ≤ 5.

*Proof.* The cases k ≤ 4 are Cor. 2.11. Let k = 5, and write
B(a) = {l : m_l ≤ a}. Each B(a) is closed for cl. Put f(C) = |{a : B(a) = C}|
for closed C. Then |↑m_i| = Σ_{C ∋ i} f(C) and n = Σ_C f(C). Summing over all
10 pairs,

    Σ_{i<j} (|↑m_i| + |↑m_j| − n) = Σ_C f(C)·[ (|C| choose 2) − (5−|C| choose 2) ]
                                  = 2 Σ_C f(C)·(2|C| − 5).

So it suffices that Σ_C f(C)(2|C| − 5) ≤ 0. If some pair satisfies the
T-criterion we are done. Otherwise, by the exhaustive classification above,
the closed sets are those of (a) or (b). In both cases f([5]) = 1 (only ⊤ is
above all m_l) and f(∅) ≥ 1 (it counts ⊥).

* (a) Closed sets have sizes 0, 1, 2 or 5. So the sum is
  ≤ −5f(∅) + 5·1 ≤ 0.
* (b) Let Q = [5] ∖ {p} be the closed 4-set. The elements with B(a) = Q form
  [m_Q, ⊤). The map β of Prop. 2.9, with c = m_Q, sends a ∈ [m_Q, ⊤)
  injectively to β(a) ≤ m_p, and β(a) ≠ m_p (otherwise a = m_Q ∨ m_p = ⊤). So
  β(a) < m_p, hence B(β(a)) = ∅, and f(Q) ≤ f(∅).
  Moreover f({i}) ≥ 1 (witness m_i) and f({i,j}) ≥ 1 (witness m_i ∨ m_j),
  because every pair is closed. So the sum is
  ≤ −5f(∅) − 3·5 − 1·10 + 3f(Q) + 5 ≤ −2f(∅) − 20 < 0. ∎

The only computer-assisted step is the classification of closure spaces on
5 points (`computations/bad_closures.py`, a few seconds; output in
`results/bad_closures_k5.txt`; reproduced by `computations/bad_closures.cpp 5`).

**Lemma 2.13 (β-injection, general form).** Let Max(J) = {m₁, …, m_k}, let
C be closed with ∅ ≠ C ≠ [k], R = [k] ∖ C and Z = cl(R). Then
β(a) = ⋁{x ∈ J : x ≤ a, x ≰ m_C} maps ↑m_C injectively into ↓m_R, with
B(β(a)) ⊆ B(a) ∩ Z. Consequently, for every closed Y with C ∩ Z ⊆ Y ⊆ Z,

    #{a : B(a) ⊇ C, B(a) ∩ Z ⊆ Y}  ≤  #{b : B(b) ⊆ Y},

that is, Σ_{C' ⊇ C, C' ∩ Z ⊆ Y} f(C') ≤ Σ_{C'' ⊆ Y} f(C'').
In particular |↑m_C| ≤ |↓m_R| for every partition [k] = C ⊔ R.

*Proof.* A join-irreducible x with x ≰ m_C is below some m_l, and l ∉ C (else
x ≤ m_C); so x ≤ m_R and β(a) ≤ m_R. Injectivity is as in Prop. 2.9:
m_C ∨ β(a) = a. Finally β(a) ≤ a and β(a) ≤ m_R give
B(β(a)) ⊆ B(a) ∩ B(m_R) = B(a) ∩ Z. If B(a) ∩ Z ⊆ Y, then B(β(a)) ⊆ Y. ∎

(The bound f(Q) ≤ f(∅) in case (b) above is the instance C = Q, Y = ∅.)

**Theorem 2.14 (six maximal join-irreducibles; computer-assisted).**
MaxJ-MK3 (and so MK3 and Frankl) holds for every finite lattice with
|Max(J)| = 6, hence for every finite lattice with |Max(J)| ≤ 6.

*Proof.* Write f, B, cl as in the proof of Theorem 2.12, with k = 6. The
following hold for every lattice:

* f(C) ≥ 1 for every closed C (witness m_C), and f([6]) = 1;
* slack(i,j) := |↑m_i| + |↑m_j| − n = Σ_{C ∋ i,j} f(C) − Σ_{C ∌ i,j} f(C)
  (Prop. 2.1);
* the injection inequalities of Lemma 2.13.

If some pair satisfies the T-criterion, Prop. 2.9 finishes. Otherwise the
closure space is one of the **109,826** closure spaces on 6 points (up to
isomorphism) that defeat the T-criterion for every pair. They are listed by
`computations/bad_closures.cpp` (exact pruning). The list was re-derived
independently in two parts. An unpruned search covers the 97,002 spaces with
at most 14 closed pairs. A hand count by Burnside's lemma covers the 12,824
spaces with all 15 pairs closed (see the remark below, and
`computations/results/bad_closures_k6_summary.txt`).
For each of them, `computations/mk3_lp_certificates.py` exhibits
nonnegative **rational** weights w_ij on the 15 pairs (not all zero) and
y_r ≥ 0 on the injection inequalities r of Lemma 2.13. The weights are read
off the dual of an LP solved in floating point. It then checks in exact
arithmetic that the linear form

    h(f) = Σ w_ij slack(i,j) − Σ_r y_r (LHS_r − RHS_r)

has h_C ≤ 0 for C ≠ [6] and h_[6] + Σ_{C≠[6]} h_C ≤ 0. Since LHS_r − RHS_r ≤ 0,
f(C) ≥ 1 and f([6]) = 1, this gives Σ w_ij slack(i,j) ≤ h(f) ≤ 0, so some
pair has slack ≤ 0. All 109,826 certificates verify
(`results/lp_certificates_k6.txt`). Numerically, the LP optimum
max_f min_{i<j} slack(i,j) is at most −5 in every case. This number is not
used in the proof. ∎

*Remark (a paper check of one subcase).* If all 15 pairs are closed, a space
is exceptional iff no 4-set is closed. Then the closed sets are ∅, the
singletons, the pairs, an arbitrary set of triples, at most one 5-set
Q = [6] ∖ {p}, and [6]. This accounts for 12,824 of the 109,826 spaces. The
uniform average over pairs already works:

    Σ_C f(C)(2|C| − 6) ≤ −6f(∅) − 4·6 − 2·15 + 0 + 4f(Q) + 6 ≤ −2f(∅) − 48 < 0,

using f(Q) ≤ f(∅) (Lemma 2.13 with C = Q, Y = ∅; drop the term if there is
no closed 5-set).

*Toward k ≥ 7.* The same scheme is a finite programme for each k:

1. classify the closure spaces on k points that defeat the T-criterion;
2. for each one, find an exact LP certificate as above.

Already for k = 7 the first step is out of reach by this method. With all
pairs closed, every 3-uniform hypergraph on 7 points gives an exceptional
space, so there are more than 2³⁵/7! ≈ 6.8 million of them, and the full
list is far larger. For unbounded k the programme cannot finish. A uniform
argument is needed, and by Theorem 3.2 such an argument would prove
Frankl's conjecture.

*Remarks.*

1. Checked exhaustively, the complement criterion holds for every lattice
   with at most 12 elements: some pair satisfies it, and the pair can even be
   taken among the maximal join-irreducibles. It is **false** in general. The
   partition lattice Π₄ (15 elements), Π₅, and the lattice of flats of the Fano
   plane PG(2,2) and its dual have **no** pair satisfying it. In these
   geometric lattices the join-irreducibles outside a flat span everything.
   MK3 still holds there with large slack. So the criterion settles a broad
   class (in particular |Max(J)| ≤ 4), but it cannot be the general route.
   The finer T-criterion of Cor. 2.11 holds for every lattice with at most 13
   elements, whatever |Max(J)| is (`results/variants_n_le_13.txt`). It is
   also defeated by matroid-like configurations (U₃,₅).
2. The map β in the proof is the same for every pair. The only obstruction to
   MK3 for the pair (u, v) is the set of a ≥ u ∨ v with β(a) ≥ u or β(a) ≥ v.
   These are the "pentagon/overflow" configurations, and any further progress
   has to count them.

---

## 3. How strong is MK3?  [proof]

**Proposition 3.1 (products).** Let L = L₁ × L₂ with |L₁|, |L₂| ≥ 2. If L₁ and
L₂ both satisfy Frankl, then L satisfies MK3.

*Proof.* J(L₁ × L₂) = J(L₁) × {⊥} ∪ {⊥} × J(L₂), and
|↑(u, ⊥)| = |↑u|·|L₂|, |↑(⊥, v)| = |L₁|·|↑v|. Take Frankl witnesses u ∈ J(L₁)
and v ∈ J(L₂). Then |↑u||L₂| + |L₁||↑v| ≤ |L₁||L₂|/2 + |L₁||L₂|/2 = |L|. ∎

**Theorem 3.2 (MK3 on K × 2 is Frankl on K).** Let K be a finite lattice with
|K| ≥ 2 and let 2 be the two-element chain. Then

    K × 2 satisfies MK3   ⟺   K satisfies Frankl.

*Proof.* The join-irreducibles of K × 2 are the elements (u, 0) with u ∈ J(K),
for which |↑(u,0)| = 2|↑u|, together with (⊥, 1), for which |↑(⊥,1)| = |K|.
(⇐) This is Prop. 3.1, since 2 satisfies Frankl.
(⇒) An MK3 pair is one of two kinds. It may be (u,0), (⊥,1), giving
2|↑u| + |K| ≤ 2|K|, so |↑u| ≤ |K|/2. Or it may be (u,0), (v,0), giving
|↑u| + |↑v| ≤ |K|, so min(|↑u|, |↑v|) ≤ |K|/2. Either way K satisfies Frankl. ∎

**Consequence.** MK3 is not a shortcut to Frankl. Any proof of MK3 contains,
on the subclass {K × 2}, a proof of Frankl's conjecture for every K. An
inductive scheme for MK3 must therefore beat exactly the obstruction that an
inductive scheme for Frankl must beat. The "pair" form does not avoid parity
or boundary losses for free.

**Corollary 3.3.** A minimal counterexample to MK3 is directly indecomposable,
and by Prop. 2.5 it is not a glued sum L₁ ⊕ L₂ with |L₁|, |L₂| ≥ 2.

*Proof.* Each factor of a nontrivial product is smaller. It therefore satisfies
MK3, and hence Frankl, or it is the 2-chain, which satisfies Frankl. Apply
Prop. 3.1. ∎

---

## 4. Exhaustive verification  [computation]

The programs are in `computations/` (see its README for build and run
instructions, and for how the enumeration was validated).

| Range | Lattices checked | MK3 failures | MaxJ-MK3 failures |
|---|---:|---:|---:|
| all lattices with \|L\| ≤ 15 | 171,432,957 | 0 | 0 for \|L\| ≤ 13 (2,326,075 lattices) |
| all lattices with \|L\| = 16 | 1,471,613,387 | 0 | — |
| all lattices with \|J(L)\| ≤ 5 (any size, up to 32) | 1,385,552 labelled families on [5] | 0 | 0 |

Validation:
* The isomorphism classes generated for each n ≤ 16 agree exactly with OEIS
  A006966 (1, 1, 1, 2, 5, 15, 53, 222, 1078, 5994, 37622, 262776, 2018305,
  16873364, 152233518, 1471613387).
* An independent brute-force program (`crosscheck_bruteforce.py`, which uses
  neither nauty nor Prop. 2.7) reproduces the counts and the MK3 statistics
  for n ≤ 9.
* The family enumerator reproduces the Moore-family counts 2, 7, 61, 2480,
  1385552.

**Observed rigidity.** Define the *slack* σ(L) = min_{u≠v∈J}(|↑u| + |↑v|) − n
(MK3 says σ ≤ 0).

* Among all lattices with |L| ≤ 16, σ = 0 occurs for exactly four lattices:
  C₃ (the 3-chain), B₂, B₃ and B₄.
* For |L| ≤ 16, σ = −1 occurs only for n ∈ {4, 5, 6, 7, 9, 15}. The two
  cases with n = 9 are 1 ⊕ B₃ and B₃ with one atom-edge subdivided.
* For n ∈ {10, …, 14, 16}, every lattice has σ ≤ −2, apart from B₄ at
  n = 16. At n = 15, σ = −1 occurs for exactly one lattice, B₄ minus a
  coatom (deleting a meet-irreducible element leaves a lattice). The pattern
  is 1 ⊕ B_k, B_k with a subdivided atom edge, and B_k minus a coatom (the
  smallest of these are the σ = −1 cases at n = 7 and 9).
  The near-Boolean searches up to 36 elements (§4 table, `near_boolean.txt`)
  found no other lattice with σ ≥ −1.
* Among lattices with |J| ≤ 5, σ = 0 occurs only for C₃ and B₂, B₃, B₄, B₅.

---

## 5. Conjectures suggested by the data  [conjecture]

**Conjecture R (rigid MK3).** If |L| ≥ 3, then σ(L) ≤ 0, with equality if and
only if L ≅ C₃ or L ≅ B_k (k ≥ 2).

**Conjecture MaxJ-MK3.** As in §1.

*Reformulation of MaxJ-MK3.* Let Max(J) = {m₁, …, m_k} and
S(a) = {i : m_i ≰ a}. Then S(a ∧ b) = S(a) ∪ S(b), S(a) = ∅ iff a = ⊤, and
S(⊥) = [k]. So 𝒯 = S(L) is a union-closed family on [k] carrying the weights
w(T) = |S⁻¹(T)|, with w(∅) = 1. MaxJ-MK3 says that some pair i ≠ j has
w-weight of {T : i, j ∉ T} at most the w-weight of {T : i, j ∈ T}.
Averaging over all pairs shows this holds whenever the mean of |↑m_i| over the
maximal join-irreducibles is ≤ n/2. Weighted union-closed statements are false
in general, so any proof must use the special structure of these fibre weights.

---

## 6. Strengthenings that are false  [computation]

The following were checked on all lattices with |L| ≤ 13. Each fails, and
small witnesses are listed.

| Variant | Statement | Smallest failure |
|---|---|---|
| pair with u ∨ v ≠ ⊤ | an MK3 pair whose join is not ⊤ (whenever such pairs exist) | C₄, the 4-chain |
| incomparable pair | an MK3 pair with u ∥ v (whenever such pairs exist) | B₂ ⊕ 1, i.e. B₂ with a new top (n = 5) |
| pair below a coatom | an MK3 pair with u ∨ v a coatom (whenever such pairs exist) | C₄, the 4-chain |
| doubled inequality | a pair with 2·\|↑(u∨v)\| ≤ \|N(u,v)\| | C₃, B₂, B₃, two lattices with n = 9 (and B₄) |
| triple sum | three distinct u, v, w ∈ J with \|↑u\|+\|↑v\|+\|↑w\| ≤ 3n/2 | 1 ⊕ B₂ (n = 5) |
| AF-max (uniform average over Max J) | mean of \|↑m\| over maximal join-irreducibles ≤ n/2 (this would imply MaxJ-MK3 and Frankl) | none with n ≤ 15 (`results/afmax_n_le_15.txt`), but **false**: the closure lattice {∅, {2}, …, {k}} ∪ {S ∋ 1} on [k] with k = 6 (n = 38, Max J = the 6 atoms, \|↑\| = 17,17,17,17,17,32, so 2Σ − kn = +6). It fails for every k ≥ 6. |
| R1 (closure localisation) | some maximal join-irreducible lying in the fewest closed sets of the Max-J closure satisfies \|↑m\| ≤ n/2 | none with n ≤ 14 (`results/closure_rule_n_le_14.txt`), but **false**: n = 99 (below) |
| R2 | every such closure-minimal point satisfies Frankl | one lattice with n = 13 |
| per-residual | for each b, Σ_{a: ρ(a)=b}(2\|B(a)\| − k) ≤ 0, where ρ(a) = ⋁{x ∈ J : x ≤ a, x ≰ m_{B(a)}} | one lattice with n = 11 (`results/afmax_n_le_15.txt`) |

---

## 7. What this does and does not establish

* It establishes MK3 for every lattice with at most 16 elements
  (1,643,046,344 lattices) and for every lattice with at most five
  join-irreducibles.
* It establishes MaxJ-MK3 (hence MK3, hence Frankl) for every finite lattice
  with at most six maximal join-irreducibles, whatever the size of the
  lattice. For at most four the proof is on paper. For five, it uses one small
  exhaustive classification of closure spaces. For six, it uses a
  classification of 109,826 closure spaces and an exactly verified LP
  certificate for each. In the family language of §1 (F = F_L on the
  universe J, where u ≤ v in J iff F_u ⊆ F_v for the stars
  F_x = {A ∈ F : x ∈ A}), this says: Frankl holds whenever the stars have at
  most six inclusion-maximal members. We have not found this statement in the
  literature, but we have not searched exhaustively.
* It establishes Frankl (and AF-max) for every finite lattice whose Max-J
  closure is a uniform closure U_{r,k} with k ≤ 10 (Theorems 10.4 and 10.6,
  §10). These are lattices with up to ten maximal join-irreducibles, of any
  size. They include U₅,₇, U₆,₈, U₆,₉ and U₇,₉, exactly the closures where
  the fibre LP behind Theorem 2.14 fails. The proof is the
  collapse-charging criterion (Theorem 10.3) together with the rigidity
  lemma, plus arithmetic checked exactly by computer. For U₅,₇ and U₆,₈ it
  is a few lines by hand, and the full pattern check was also done by two
  independent programs. This is a narrow class: it shows the method can
  control collapse, not that it covers all of k = 7.
* It establishes Frankl for every finite lattice whose Max-J closure is a
  punctured star P_k, for every k (Theorem 12.4, a short proof by hand).
  This is the family that defeats every symmetric budget (Theorem 9.2). It
  also gives the residual LP (§12), a per-closure test without (★). It
  certifies Frankl, with exact certificates, for U₅,₇, U₆,₈, U₇,₉ and U₈,₁₀
  independently of §10, for U₆,₉ and U₇,₁₀ once the pair-count cuts of §12.5
  are added, and for every sampled hard closure with k = 7.
  These are samples, not a classification of k = 7.
* It establishes that MK3 is at least as hard as Frankl, in the precise sense
  of Theorem 3.2.
* It does **not** prove Frankl's conjecture, MK3, or MaxJ-MK3 in general.
  Frankl's conjecture for all union-closed families with at most 50 members,
  or on a ground set of at most 12 elements, is already known from the
  literature. The small-lattice computations here are evidence about the
  stronger statement MK3, not new evidence for Frankl.

---

## 8. Looking for a counterexample  [computation + analysis]

Frankl's conjecture in the form used here fails for L iff **every** maximal
join-irreducible has |↑m_i| > n/2. A join-irreducible u ≤ m_i has
|↑u| ≥ |↑m_i|, so only the maximal ones matter. In the notation of §2
(closure space on Max J, fibre sizes f(C)), a counterexample therefore needs

    2 Σ_{C ∋ i} f(C) − Σ_C f(C) > 0   for every i,

together with f(C) ≥ 1, f([k]) = 1 and the injection inequalities of
Lemma 2.13. This is an LP feasibility question for each closure space
(`computations/counterexample_search/frankl_lp.py`).

* By Theorem 2.14 no counterexample has |Max J| ≤ 6.
* **For k = 7 the LP relaxation is not enough.** For the uniform matroid
  U₅,₇ (closed sets: all sets of size ≤ 4, and [7]) the LP is feasible.
  An explicit profile has f(∅) = 5, f = 1 on sets of size 1–3, and f = 5 on
  every 4-set. Then n = 244, and each m_i has |↑m_i| = 123 > 122. The same
  happens for U₆,₈, U₆,₉ and U₇,₉. So Lemma 2.13 alone cannot extend
  Theorem 2.14 to k = 7.
* **Extra structure kills the small profiles.** Let C be a 4-set and R its
  complement. The β-images of the f(C) − 1 elements a ≠ m_C with B(a) = C
  are distinct elements b with B(b) = ∅, b ≤ m_R and b ≰ m_C. Such a b lies
  below m_T for an *intersecting* family of triples T, so it serves at most
  15 of the 35 four-sets (Erdős–Ko–Rado). Hence 35(f₄ − 1) ≤ 15(f(∅) − 1),
  which excludes the profile above. Profiles with f(∅) ≥ 20 survive this
  bound, for example f(∅) = 20, f₄ = 9, n = 399, |↑m_i| = 203.
* **Why they are still unlikely.** Those profiles assume f = 1 on sets of
  size 1–3. In a real lattice the elements m_i ∨ b (b one of the many
  "∅-elements") have small B-sets, and each such element pushes every
  |↑m_j| − n/2 down on average. Ruling this out, or realising it, needs
  a finer bookkeeping of which b lie below which m_S. This is the most
  concrete lead found here. Either a new inequality excludes these profiles
  (giving Frankl for k = 7), or a lattice realises one (a counterexample).
* A targeted search over closure systems with exactly this U₅,₇ skeleton
  (`counterexample_search/u57.cpp`, 6–9 extra points) never got closer than
  min_e (2·freq_e − n)/n ≈ −0.146. Real lattices of this shape look far from
  the LP profile.
* **Uniform averaging is not enough.** Uniform weights over pairs reduce
  MaxJ-MK3 to AF-max (§6), and AF-max is false from k = 6 on. So any proof
  along these lines must use non-uniform pair weights, as the certificates
  of Theorem 2.14 do. The data hide this: AF-max has no counterexample with
  n ≤ 15.
* Direct searches (`counterexample_search/`) on union-closed families with
  13–15 points, and on closure systems given by Horn implications with 13–16
  points, never got past the Boolean equality case.

Context. Frankl holds for families with at most 50 sets and for ground sets
of at most 12 points. Every known general bound gives an element in at least
≈ 38% of the sets. So a counterexample has every element in roughly
38–50% of the sets, more than 12 points, and more than 50 sets.

**The collapse phenomenon (where k = 7 gets stuck).** Every element has a
residual decomposition a = m_{B(a)} ∨ ρ(a), with
ρ(a) = ⋁{x ∈ J : x ≤ a, x ≰ m_{B(a)}}. If ρ(a) were always "below" the
maximal join-irreducibles, so that B(ρ(a)) = ∅, then grouping the elements
by residual would turn the averaging into down-set averaging, which is
always ≤ k/2. The smallest lattice where this fails has n = 11. Its atoms
are 1, 3, 4, 6, 7, with 5 = 1 ∨ 6 ∨ 7 and 2 = 3 ∨ 4 > 5. The maximal
join-irreducibles are 1, 6, 7, 9, 10, where 9 > 3 and 10 > 4. Here the join
2 of the two *non-maximal* join-irreducibles 3, 4 already lies above three
maximal ones, so ρ(2) = 2 has |B| = 3 > k/2. In this "collapse" a join of low
join-irreducibles jumps over several maximal ones. It is exactly what the
U₅,₇ LP profile exploits, and what the injection lemma cannot see. Any
extension of Theorem 2.14 to k = 7 needs an inequality that controls
collapse, that is, one that bounds how many elements are generated above
m_S by joins of join-irreducibles lying outside ↓m_S. This is where
non-distributivity, the heart of the conjecture, enters.

**Collapse defeats closure-only rules (counterexample to R1).** Take
maximal points 0, 1, 2, 3 with Max-J closure: closed sets ∅, singletons,
{0,1}, {0,2}, [4]. Below m₁ and m₂ hang blocks X₁, X₂ of t lower
join-irreducibles. Every join x ∨ y with x ∈ X₁, y ∈ X₂ lies above m₃,
which is collapse. As a closure system on 4 + 2t points: 1 → X₁, 2 → X₂,
{x, y} → 3, and every non-closed set of maximal points forces everything.
Point 3 is the **unique** point in the fewest closed sets (2), yet for
t = 3 the lattice has n = 99 and |↑m₃| = 65 > 49.5. This was verified
independently: lattice axioms, J, Max J and the up-set sizes were recomputed
from the 99 closed sets. For t = 4: n = 323, |↑m₃| = 257 ≈ 0.80 n. Frankl
still holds (m₁ and m₂ have |↑| = 3). Moral: collapse can push the up-set
of any one prescribed maximal join-irreducible towards the whole lattice.
So no rule that picks the Frankl witness from the closure space alone can
work; the witness depends on the fibres. The symmetric attempts to lift
*every* maximal join-irreducible at once
(`counterexample_search/sym_collapse.py`, `r1_adv.py`) all fail. Lifting
one point costs the free lower part, which deflates the points whose blocks
are used. That trade-off is the mechanism a proof has to capture.

## 9. The collapse budget  [proof + computation + conjecture]

Section 8 showed that collapse is the obstruction and that it cannot lift
every maximal join-irreducible at once. This section turns that trade-off
into an exact identity, proves that no *symmetric* version of a budget
holds, and isolates one asymmetric inequality, CB, that survives every
test. **CB implies Frankl and is not proved.**

### 9.1 The exact budget identity  [proof]

Fix a maximal join-irreducible m and put
β_m(a) = ⋁{x ∈ J : x ≤ a, x ≰ m} for a ∈ ↑m.

- Every join-irreducible below a is either ≤ m or counted in β_m(a), so
  a = m ∨ β_m(a). Hence β_m is injective on ↑m.
- Let I_m = β_m(↑m). Define
  - cim(m) = |I_m ∩ ↑m|, the **collapse**: elements above m that are
    generated without using anything below m;
  - nim(m) = |(L ∖ ↑m) ∖ I_m|, the **deficit**: elements not above m that
    β_m misses.

**Lemma 9.1.** 2|↑m| − n = cim(m) − nim(m).

*Proof.* |↑m| = |I_m| = cim(m) + |I_m ∖ ↑m|, and
n − |↑m| = |I_m ∖ ↑m| + nim(m). Subtract the second equation from the
first. ∎

So Frankl holds at m if and only if cim(m) ≤ nim(m). In particular it holds
whenever cim(m) = 0; the coloop corollary is a special case.

In an **atomistic** lattice, i.e. a closure system on [k] with ∅ and every
singleton closed, the maximal join-irreducibles are the atoms, and the
quantities become
- cim_i = c_i = #{closed A ∋ i : A ∖ i not closed}, and
- nim_i = g_i = #{closed B ∌ i : B ∪ i not closed}.

Lemma 9.1 was rechecked by machine on every lattice with n ≤ 14
(`enum_budget.cpp`, column `identity`).

### 9.2 No symmetric budget  [proof]

**The punctured star P_k.** Points 0, …, k−1. The closed sets are:
- ∅ and all singletons;
- every S ∋ 0 with |S| ≤ k − 2;
- [k].

This family is intersection-closed and has no coloop. Its parameters are:
- n = 2^{k−1} + 1;
- |↑m_0| = 2^{k−1} − k + 1;
- |↑m_j| = 2^{k−2} − k + 3 for j ≥ 1.

For the centre, nim_0 = 0, so ex_0 = cim_0: point 0 is pure collapse. All
of this was verified by brute force for k ≤ 10 (`punctured_star.py`).

**Theorem 9.2.** For every real p, the power mean
M_p(|↑m_0|, …, |↑m_{k−1}|) exceeds n/2 in P_k for all large k. This covers
the arithmetic mean (AF-max, already false for k ≥ 8, n = 129), the geometric
mean (false from k = 8) and the harmonic mean (false from k = 9).

*Proof.* M_p is increasing in p, so it suffices to treat p < 0. Put
x = |↑m_0|/(n/2), y = |↑m_j|/(n/2) = 1 − δ with δ = (2k−5)/n, and s = −p.

- M_p ≤ n/2 is equivalent to (x^p + (k−1)y^p)/k ≥ 1.
- y^p = (1−δ)^{−s} ≤ 1 + 2sδ once sδ ≤ 1/2.
- So the left side is at most 1 + (x^p − 1 + 2s(k−1)δ)/k.
- As k → ∞: x^p → 2^p < 1, while (k−1)δ = (k−1)(2k−5)/(2^{k−1}+1) → 0.
- Hence the left side is eventually < 1. ∎

**Moral.** The Frankl witnesses (the leaves) have margin only 2k − 5, while
the collapsed centre has an excess of order n. So any correct budget must
give a pure-collapse point essentially zero weight. "Conservation" in any
symmetric averaged form is false.

### 9.3 Candidate inequalities  [computation]

All of the following imply Frankl.

| candidate | statement | status |
|---|---|---|
| B_t | some i has cim_i ≤ t_i, where t_i counts elements not above m_i that genuinely use ↓m_i | false at n = 5 (M₃); the bound is too lossy |
| R3 | some maximal join-irreducible with the fewest m-free elements above it satisfies Frankl | none for n ≤ 14, but **false**: atomistic, n = 44, on 7 points, with implications 0,5→6; 2,3→4; 0,6→5; 5,6→0; 3,4→2; 2,5→1; 2,4→3; 4,5→1; 2,3,4,5,6→1; 0,1,2,5→6. Up-set excesses (−10, 6, −12, −8, −12, −16, −10); collapse counts (7, 6, 8, 8, 8, 7, 7). Independently rechecked. |
| GM | Σ_i log(nim_i/cim_i) ≥ 0 | false at n = 9 (37 failures at n = 14) |
| W | Σ_i ex_i/c_i ≤ 0, where c_i counts all m_i-free elements above m_i | no failure found (same tests as CB) |
| **CB** | **Σ_i nim_i/cim_i ≥ k**, when every cim_i > 0 | **no failure found** |

**Collapse-budget conjecture (CB).** In every finite lattice whose maximal
join-irreducibles m_1, …, m_k all have cim_i > 0,
  Σ_{i=1}^k nim_i / cim_i ≥ k,
or equivalently Σ_i (2|↑m_i| − n)/cim_i ≤ 0.

CB implies Frankl. If some cim_i = 0, Frankl holds at m_i. Otherwise, if
Frankl failed, every ratio nim_i/cim_i would be < 1 and the sum would be
< k.

CB is asymmetric in the right way:
- a pure-collapse point (nim = 0) contributes 0;
- a Frankl witness contributes its ratio, which is ≥ 1;
- CB says the witnesses must pay back, on average, for the collapsed
  points.

**Evidence.**
- *Exhaustive.* All 19,199,439 lattices with n ≤ 14: no failure
  (`results/collapse_budget_n_le_14.txt`).
- *Adversarial families* (`budget_check.py`): stars, punctured stars
  (k ≤ 9), and the R1 counterexamples of §6 (n = 15, 35, 99).
- *Hill climbing* (`budget_climb.cpp`): over closure systems on 7 and 9
  points, atomistic and general.
- *Two-orbit families.* Exact two-orbit size-pattern families
  (`twoorbit.py`, `twoorbit_climb.py`) with |P|, |C| ≤ 14 and
  lattices up to about 10^8 elements. There CB has an exact closed form
  in binomial coefficients.

**CB is far from tight.** Over all lattices with every cim_i > 0:
- the largest value of Σ_i ex_i/cim_i is −3, attained only by M₃
  (n = 5);
- for 6 ≤ n ≤ 14 the maximum is ≤ −6;
- the best value found by hill climbing is −3 again.

This suggests a strengthening: Σ_i nim_i/cim_i ≥ k + 3. The slack is the
first sign that a proof of CB might have room to lose constants.

**What a proof would need.** For k = 2, CB is the coloop corollary, since
both excesses are ≤ 0. The first open case is a lattice with no coloop in
its Max-J closure. There a proof must relate collapse onto m_i (cim_i) to
the deficits nim_j of the points whose lower parts generate it, as in §8.
The available tools are β-injection and the k ≤ 6 LP certificates. They
see only closure-level data and fibre sizes, not cim and nim, so a new LP
with these variables is the natural next step.

## 10. Collapse charging: a criterion that goes past the fibre LP  [proof + computation]

§8 found that the fibre LP (Lemma 2.13 plus f ≥ 1) cannot exclude a
counterexample for the Max-J closures U₅,₇, U₆,₈, U₆,₉ and U₇,₉. This section
proves Frankl for the first two of these. The proof is built from the β-maps of
§9, organised around *residuals*, and the key new ingredients are two
facts about one residual b.

### 10.1 Setting

Let L be a finite lattice. Its Max-J closure (cl, 𝒞) lives on [k], and the
skeleton elements m_S are one per closed S. Put w(S) = 2|S| − k. Then

  Σ_i (2|↑m_i| − n) = Σ_{a∈L} w(B(a)) = W₀ + Σ_{a non-skeleton} w(B(a)),

where W₀ = Σ_{S∈𝒞} w(S). Call C ∈ 𝒞 *positive* if w(C) > 0.

Assume:

(★) every positive C satisfies C ∩ cl([k]∖C) = ∅.

For a ∈ L put ρ(a) = ⋁{x ∈ J : x ≤ a, x ≰ m_{B(a)}}. Then a = m_{B(a)} ∨ ρ(a).
Every join-irreducible below ρ(a) lies below some m_j with j ∉ B(a), so
ρ(a) ≤ m_{[k]∖B(a)} and B(ρ(a)) ⊆ B(a) ∩ cl([k]∖B(a)).

So under (★), every non-skeleton a with positive B(a) = C has a residual
b = ρ(a) with B(b) = ∅ and b ≠ 0. Moreover b ≤ m_{C^c}, and no join-irreducible
below b lies below m_C; in particular b ≰ m_C. We say that **b serves C**.
The map a ↦ (ρ(a), B(a)) is injective, because a = m_C ∨ b.

Let P_b be the set of closed sets served by b.
- If C, C′ ∈ P_b, then cl(C′^c) ⊄ C. Otherwise b ≤ m_{C′^c} ≤ m_C.

### 10.2 Two lemmas about one residual

Fix b with B(b) = ∅ and put φ_b(S) = B(m_S ∨ b).

**Lemma 10.1 (closure).** φ_b is a closure operator on [k]. Its closed sets
form an ∩-closed family G_b that contains P_b and ∅. For Z ∈ G_b the element
m_Z ∨ b has B = Z.

*Proof.*
- Extensive and monotone: clear.
- Idempotent: m_{φ_b(S)} ≤ m_S ∨ b, so m_{φ_b(S)} ∨ b = m_S ∨ b.
- If C ∈ P_b then m_C ∨ b is the served element a, and B(a) = C. ∎

**Lemma 10.2 (confinement).** For every S and every C ∈ P_b:
- φ_b(S) ⊆ cl(S ∪ C^c);
- if moreover S ⊆ C, then φ_b(S) ⊆ C.

*Proof.* m_S ∨ b ≤ m_S ∨ m_{C^c}. For the second statement,
φ_b(S) ⊆ φ_b(C) = C. ∎

Write U_P(S) for the intersection of all these bounds. Then
φ_b(S) ∈ [S, U_P(S)].

### 10.3 Charging

Let e be a non-skeleton element with Z = B(e) ≠ ∅ and w(Z) < 0.

**Uniqueness.** For a positive C ⊋ Z, at most one residual b with C ∈ P_b
satisfies e = m_Z ∨ b. Indeed, m_C ∨ e = m_C ∨ b is the served element, and
its residual is b.

**Charge.** Let N_Z = #{positive C ⊋ Z}. Charge each such *use* (b, C) of e
the amount −w(Z)/N_Z. Then e receives at most |w(e)| in total.

Every residual b ≠ 0 is itself a non-skeleton element of weight −k. Hence

  Σ_i (2|↑m_i| − n) ≤ W₀ + Σ_{residuals b} value(P_b),

with

  value(P) = Σ_{C∈P} w(C) − k − min_G Σ_{Z∈G} c′_P(Z),
  c′_P(Z) = #{C ∈ P : Z ⊊ C} · (−w(Z))/N_Z  (for Z ≠ ∅ with w(Z) < 0; 0 otherwise).

The minimum runs over ∩-closed families G ⊇ P that contain a member in
[S, U_P(S)] for every closed S. This minimum is monotone in P.

**Theorem 10.3 (collapse-charging criterion).** Suppose:
- (★) holds;
- W₀ ≤ 0;
- value(P) ≤ 0 for every nonempty family P of positive closed sets with
  cl(C′^c) ⊄ C for all C, C′ ∈ P.

Then Σ_i (2|↑m_i| − n) ≤ W₀. In particular some maximal join-irreducible
satisfies |↑m_i| ≤ n/2, so Frankl holds for L.

The last hypothesis is a finite check per closure space. To certify it, a
**lower** bound for the minimum is enough. The programs use:
- the ∩-closure of P;
- an exact minimum-cost cover of the points by sets allowed by confinement;
- a packing bound over requirements |S| ≤ 3.

Branch and bound is sound because the true minimum is monotone in P.

### 10.4 Results

**Theorem 10.4.** Let L be a finite lattice whose maximal join-irreducibles
m₁, …, m_k have Max-J closure U₅,₇ or U₆,₈ (the closed sets are all sets of size
≤ k − 3, together with [k]). Then

  Σ_i (2|↑m_i| − n) ≤ −98 for U₅,₇,   ≤ −160 for U₆,₈.

In particular Frankl's conjecture holds for L, and so does AF-max.

*Proof.* (★) holds: a positive C has size ≥ 4 (resp. 5), and its complement
has size ≤ 3 and is closed. W₀ = −98 (resp. −160). The pattern check:

| closure | patterns | criterion used | max value(P) | verified by |
|---|---|---|---|---|
| U₅,₇ | 1,278,685 families of 4-sets with pairwise unions ≠ [7] | ∩-closure only | −4 | `collapse_charging_u57_verify.cpp` (complete enumeration), `collapse_charging_u57_lp_patterns.py` (separate enumeration, 471 cost vectors) |
| U₅,₇ | same | with confinement | −7 | `collapse_charging.cpp`, `collapse_charging_verify.py` |
| U₆,₈ | all families of 5-sets with pairwise unions ≠ [8] (branch and bound) | ∩-closure only | **+10** (insufficient) | `collapse_charging.cpp 6 8 0 0` |
| U₆,₈ | same | with confinement | **−62/7** | `collapse_charging.cpp` (integer arithmetic), `collapse_charging_verify.py` (independent, exact rationals) |

∎

**How this relates to the fibre LP.**
- For U₅,₇ the same accounting, in symmetrised LP form
  (`collapse_charging_u57_lp.py`, 471 columns), is infeasible as soon as
  Frankl is assumed to fail. The old fibre LP was feasible there. The
  charging weights 1/4, 3/10, 1/4 (for |Z| = 1, 2, 3) give an infeasibility
  certificate for that LP.
- For U₆,₈ the ∩-closure alone is not enough. The extremal pattern is
  "all ten 5-sets through a fixed triple T". In it, every m_i ∨ b would
  have to collapse onto T.
- The confinement lemma forbids this collapse: b ≤ m_W for each triple
  W ⊆ [8]∖T, so m_i ∨ b ≤ m_{W∪i} and B(m_i ∨ b) = {i}. Each such forced
  low element costs. This is the first concrete instance of a "collapse
  budget" that is provable.

**Sanity check on actual lattices.** Random closure systems with the U₅,₇
skeleton on 10–11 points were generated, and those whose Max-J closure
really is U₅,₇ were kept (`counterexample_search/u57_theorem_sanity.py`).
The largest value of Σ_i (2|↑m_i| − n) seen was −154, consistent with
≤ −98.

**Scope and limits.**
- U₆,₉ and U₇,₉ have far larger pattern spaces (stars of 56 sets), and the
  branch and bound did not finish on them within an hour. §10.5 settles
  them, and every other uniform closure with k ≤ 10, by a shorter argument.
- (★) fails for most closure spaces. A positive closed set can meet the
  closure of its complement, and then residuals can themselves lie above
  maximal join-irreducibles. Handling that needs a recursive version of
  the charging, with residuals of residuals.
- The weights w are uniform. Theorem 2.14 needed non-uniform pair weights,
  and the punctured star of §9 shows uniform weights cannot work in
  general. The whole argument goes through verbatim with
  w_λ(S) = 2λ(S) − λ([k]) for any λ ≥ 0, which is the bridge to the
  certificates of Theorem 2.14.

### 10.5 Rigidity, and all uniform closures with k ≤ 10  [proof]

**Lemma 10.5 (rigidity).** Let C ∈ P_b and S ⊆ C. Then
φ_b(S) ⊆ C ∩ cl(S ∪ C^c). In particular, if C ∩ cl(S ∪ C^c) = S, then S ∈ G_b,
so m_S ∨ b is an element with B = S.

*Proof.* Combine both parts of Lemma 10.2. ∎

For the uniform closure U_{r,k}, the closed sets are all sets of size ≤ r−1
together with [k]. If |S| + (k − |C|) ≤ r − 1, then S ∪ C^c is closed and S is
rigid. So every served C pays, through its own rigid subsets alone,

  rigid(s) = Σ_{t=1}^{min(r−1−k+s, s−1), 2t<k} C(s,t)·(k−2t)/N_t,  where s = |C|.

In U_{r,k}, (★) holds automatically: a positive C has |C| > k/2, so
|C^c| < k/2 < r − 1 and C^c is closed. Also W₀ = −Σ_{s=r}^{k−1} C(k,s)(2s−k) < 0.
Two served sets are compatible iff their complements meet. So for each size
s, the served sets of size s have complements forming an intersecting
family, and there are at most C(k−1, k−s−1) of them (EKR).

**This gives short human proofs of Theorem 10.4.**
- U₅,₇: a served 4-set gains +1 and has 4 rigid singletons. Each costs
  5/20 = 1/4, so the net is 0 and value ≤ −7.
- U₆,₈: a served 5-set gains +2. It has 5 rigid singletons (6/35 each) and
  10 rigid pairs (1/5 each), so the net is −6/7 and value ≤ −8.

Both match the exact maxima found by computer.

**Theorem 10.6.** Let L be a finite lattice whose Max-J closure is a uniform
closure U_{r,k} with k ≤ 10 (any 2 ≤ r ≤ k − 1). Then

  Σ_i (2|↑m_i| − n) ≤ W₀ < 0.

So Frankl holds for L, and so does AF-max.

*Proof.* Theorem 10.3 applies, with value(P) bounded by one of three
arguments. `computations/collapse_charging_uniform.py` checks each case in
exact rational arithmetic and prints the bound used.
- **(A)** Every served size has net gain w(C) − rigid(s) ≤ 0. Then
  value ≤ −k. This covers U₄,₅, U₅,₆, U₅,₇, U₆,₇, U₆,₈, U₇,₈, U₈,₁₀, and
  trivially every r ≤ ⌊k/2⌋ + 1, where no positive closed set exists.
- **(B)** The EKR-weighted sum Σ_s max(net(s), 0)·C(k−1, k−s−1) is < k. For
  example, U₈,₉ gives value ≤ 28·516/5005 + 8·4/143 − 9 = −4211/715. This
  also covers U₇,₉ (−77/9) and U₉,₁₀.
- **(C)** Rigidity plus pairwise intersections. For C ∈ P, the partners
  C′ ∈ P∖C meet C in sets Z = C ∩ C′ ∈ G_b.
  - Z is *free* if it is rigid or has weight ≥ 0. At most F(s) partners
    have free Z.
  - Each costly Z is shared by at most M(s) partners and costs at least
    c_min(s).
  - So C pays at least rigid(s) + c_min(s)·⌈(p−1−F(s))/M(s)⌉, where p = |P|.

  Maximise over p up to the EKR bound. U₆,₉ gives value ≤ −87/14: here
  F = 0, M = 6, c_min = 1/7, net 1/2, and the worst case is p = 13.
  U₇,₁₀ gives value ≤ −5/3. ∎

The same three bounds settle *no* further case with k = 11, 12. Examples
are U₇,₁₁ and U₈,₁₂; their pattern spaces need the full ∩-closure and
confinement (the MILP of `collapse_charging_milp.py` or the branch and
bound). As a floating-point cross-check, the MILP, which uses rigidity
plus pairwise intersections, reproduces the exact maxima −4, −7 and −62/7
for U₅,₇ and U₆,₈. It gives maxima −7.5 (U₆,₉), −8.98 (U₇,₉) and −5.89
(U₈,₉), consistent with the exact bounds above.

**What this shows about the programme.** For every uniform closure with
k ≤ 10, the "collapse budget" is now a theorem. A residual b can push
elements above maximal join-irreducibles (+w(C) for each served C). But
the confinement it inherits from b ≤ m_{C^c} forces it to create low elements
m_S ∨ b. By the uniqueness lemma these can be charged, and they more than
pay for the gain. The general obstacle is that (★) fails for non-uniform
closures, where residuals can themselves be collapsed.

## 11. Lifting from the skeleton: what a "collapse potential" can and cannot be  [computation + analysis]

Section 10 proves, for special closures, Σ_i ex_i(L) ≤ W₀. Here
ex_i(L) = 2|↑m_i| − n, and W₀ is the same sum for the **skeleton**
L_𝒞, the lattice of closed sets of the Max-J closure, with all fibres equal
to 1. A recursive "collapse potential" for arbitrary L would have to
generalise this. This section tests what such a statement can possibly
look like.

Notation:
- es_i = 2·#{C ∈ 𝒞 : i ∈ C} − |𝒞| is the skeleton excess;
- d_i = ex_i(L) − es_i is the *lift*; it equals 2·#{non-skeleton a : i ∈ B(a)}
  minus the number of non-skeleton elements.

**The base case is open.** Every atomistic lattice is its own skeleton
(d = 0). So any reduction of this kind ends at Frankl for atomistic
lattices. That case contains the geometric lattices (atomistic upper
semimodular), and as far as we know it is open. A lifting statement can
therefore at best **reduce** Frankl to atomistic lattices. It cannot prove
Frankl on its own.

**Uniform weights are impossible on both sides.**
- On the skeleton, uniform weights fail: the punctured star (§9) is
  atomistic with Σ_i es_i > 0.
- On the lift, uniform weights fail too: Σ_i d_i ≤ 0 holds for every
  lattice with n ≤ 13, but fails for one lattice at n = 14. It fails more
  strongly at n = 65 (Σ d = +18): there |J| = 9 and k = 8, so a single
  non-maximal join-irreducible suffices. That example was rechecked
  independently. Further failures were found by hill climbing at n = 83
  and n = 672.
- In these examples the lift raises exactly the points that already fail
  Frankl in the skeleton (d = +14 there), while lowering the skeleton
  witnesses.

**Closure-determined weights fail as well.** Let W = {i : es_i ≤ 0} be the
skeleton Frankl witnesses, which is closure data. The linear statement
LC_W: Σ_{i∈W} d_i ≤ 0 would, together with Frankl for atomistic lattices,
imply Frankl. It holds for n ≤ 13 and survives hill climbing on 9–11
points, but it **fails at n = 14**. Data of the counterexample:
- k = 7;
- closed sets: ∅, the singletons, {1,…,5}, {0,…,5}, [7];
- every point is a skeleton witness, d = (−1, 1, 1, 1, 1, 1, −3), so
  Σ_W d = +1.

Restricting to argmin es (LC_min) already fails at n = 13. So, as with R1
in §8, no fixed *rule* of this kind works. (This example has a coloop,
point 6, so Frankl holds there by the coloop corollary. §12 shows that
closure-determined weights do exist for this closure. What fails is the
particular rule "uniform on W", not closure-determined weights as such.)

**What survives.** These hypotheses have no failure among all 19,199,439
lattices with n ≤ 14, nor in any search
(`results/lift_n_le_14.txt`, `enum_lift.cpp`, `lift_climb.cpp`):
- **H_point:** some i has es_i ≤ 0 and d_i ≤ 0. That is, some skeleton
  Frankl witness lies in at most half of the B-sets of the non-skeleton
  elements.
- **H_λ:** some probability vector λ has λ·es ≤ 0 and λ·d ≤ 0.

Both imply Frankl, and both include Frankl for atomistic lattices. They
are selection statements, not potentials: the good i depends on L.

**Consequence for the proof programme.** A potential Ψ that is linear in
the elements with fixed closure-determined weights, and that would prove
Frankl by summing, does not exist in the forms tested: uniform, W-uniform,
argmin-uniform. The positive results of §10 work because there (uniform
closures, or (★)) symmetry makes the uniform weights legitimate. A general
argument must choose its weights after seeing the closure, by something
better than a fixed rule. The LP certificates of Theorem 2.14 do this, and
§12 extends them with residual variables.

## 12. The residual LP: closure-determined certificates without (★)  [proof + computation]

§10 needs (★) or a uniform closure. This section drops both. Each
non-skeleton element is tracked by the closed set B(ρ(a)) of its residual,
and only inequalities valid in **every** lattice are kept. The result is one
LP per closure space. If it is infeasible, Frankl holds for every lattice
with that Max-J closure. The Farkas multipliers of the Frankl rows give a
probability vector λ on [k], depending only on the closure, with
λ·ex(L) < 1, and hence some ex_i(L) ≤ 0. Here ex_i = 2|↑m_i| − n. This is
the plan-3 variant of the "H_λ" programme of §11, in its strongest form:
the weights are closure-determined.

### 12.1 The inequalities

Fix a closure space (𝒞, cl) on [k] with ∅ and all singletons closed, and a
lattice L whose Max-J closure it is. For closed C write
f(C) = #{a : B(a) = C}. Then f(C) ≥ 1 (witness m_C) and f([k]) = 1 (an element
above every m_i is above every join-irreducible, so it is ⊤). For
C ∉ {∅, [k]} and closed D write

  x(D, C) = #{a : B(a) = C, a ≠ m_C, B(ρ(a)) = D},

where ρ(a) = ⋁{x ∈ J : x ≤ a, x ≰ m_C} is the residual of §10.1.

**Lemma 12.1 (residual facts).** Let a ≠ m_C with B(a) = C ∉ {∅, [k]},
b = ρ(a) and D = B(b). Then:
1. a = m_C ∨ b;
2. D ⊆ C ∩ cl(C^c);
3. for every closed Z ⊆ C the element e = m_Z ∨ b satisfies
   cl(Z ∪ D) ⊆ B(e) ⊆ C ∩ cl(Z ∪ C^c);
4. e is not a skeleton element, and a = m_C ∨ e.

*Proof.*
1. Every join-irreducible below a lies below m_C or below b.
2. A join-irreducible x ≤ b lies below some m_j. If j ∈ C then x ≤ m_C,
   which is excluded. So j ∉ C, x ≤ m_{C^c}, and b ≤ m_{C^c}. Hence
   D ⊆ B(m_{C^c}) = cl(C^c), and D ⊆ B(a) = C because b ≤ a.
3. e ≥ m_Z ∨ m_D, so B(e) ⊇ cl(Z ∪ D). Also e ≤ a gives B(e) ⊆ C, and
   e ≤ m_Z ∨ m_{C^c} gives B(e) ⊆ cl(Z ∪ C^c).
4. m_C ∨ e = m_C ∨ b = a, because Z ⊆ C. If e = m_Y with Y = B(e) ⊆ C,
   then a = m_C ∨ m_Y = m_C, a contradiction. ∎

Call a closed D ⊆ C ∩ cl(C^c) **compatible** with C if, for every closed
Z ⊆ C, cl(Z ∪ D) ⊆ C ∩ cl(Z ∪ C^c). By part 3, x(D, C) = 0 unless D is
compatible. For compatible D and closed Z ⊊ C put

  I_Z(D) = {Y ∈ 𝒞 : cl(Z ∪ D) ⊆ Y ⊆ C ∩ cl(Z ∪ C^c)}.

**Lemma 12.2 (interval injection).** Let C ∉ {∅, [k]}, let Z ⊊ C be closed,
and let D₀ be compatible with C. If C ∉ I_Z(D₀), then

  Σ_{D : I_Z(D) ⊆ I_Z(D₀)} x(D, C)  ≤  Σ_{Y ∈ I_Z(D₀)} (f(Y) − 1).

*Proof.* Send a non-skeleton a with B(a) = C and B(ρ(a)) = D to
e = m_Z ∨ ρ(a).
- By Lemma 12.1(4), a = m_C ∨ e, so the map is injective.
- Also e is non-skeleton, with B(e) ∈ I_Z(D) ⊆ I_Z(D₀).
- The right side counts all non-skeleton elements with B in I_Z(D₀). ∎

The **residual LP** of the closure space has variables f(C) ≥ 1
(f([k]) = 1) and x(D, C) ≥ 0 for compatible pairs, and these constraints:
- **(L)** f(C) − 1 = Σ_D x(D, C) for C ∉ {∅, [k]};
- **(H)** Lemma 12.2, for all C, Z and D₀ as there;
- **(B)** the β-injection inequalities of Lemma 2.13;
- **(F)** 2 Σ_{C ∋ i} f(C) − Σ_C f(C) ≥ 1 for every i ∈ [k]. This holds for
  every i iff no maximal join-irreducible satisfies |↑m_i| ≤ n/2.

Without the x-variables, (H) and (L), this is the fibre LP of §8 and
Theorem 2.14.

**Theorem 12.3.** If the residual LP of (𝒞, cl) is infeasible, every finite
lattice with Max-J closure (𝒞, cl) has a maximal join-irreducible m_i with
|↑m_i| ≤ n/2. In particular it satisfies Frankl.

*Certificate.* `computations/residual_lp.py` (`certificate`) solves
max t subject to ex_i ≥ t, with a small bonus ε·Σ v that buys strict dual
slack. It rounds the multipliers λ ≥ 0 of the ex-rows and μ ≥ 0 of
(H), (B) to rationals, and normalises Σλ = 1. It then sets the free
multipliers ν_C of (L) exactly: each x(·, C) occurs in exactly one
(L)-row, so the best ν_C is a maximum. Finally it checks in exact
arithmetic that

  g(v) = λ·ex(v) − Σ_r μ_r (A_r v − b_r) + Σ_C ν_C (L_C(v) − 1)

has coefficient ≤ 0 on every variable that has only a lower bound. Then for
every feasible v, λ·ex(v) ≤ g(v) ≤ G, the value of g at the lower bounds.
If G < 1, the vector ex is not ≥ 1 everywhere. Since ex_i is an integer,
some ex_i ≤ 0.

### 12.2 Results  [computation, exact certificates]

`computations/residual_lp_certify.py named`. "Margin" is the LP value
max min_i ex_i (capped at 1); margin ≤ 0 means Frankl is proved. G is the
exactly verified certificate bound.

| closure | k | fibre LP margin | residual LP margin | exact G |
|---|---|---|---|---|
| U₅,₇ | 7 | 1 (fails) | −14 | −14 |
| U₆,₈ | 8 | 1 (fails) | −20 | −20 |
| U₇,₉ | 9 | 1 (fails) | −27 | −27 |
| U₆,₉ | 9 | 1 (fails) | 1 (fails) | — |
| punctured star P_k, k = 5..10 | k | −5, −3, 0, 0, 0, 0 | −5, −7, −9, −11, −13, −15 | same |
| LC_W example of §11 | 7 | −7 | −7 | ≈ −7 |

Over all uniform closures U_{r,k} with 5 ≤ k ≤ 10, the residual LP certifies
every case except U₆,₉ and U₇,₁₀. The fibre LP fails at U₅,₇, U₆,₈, U₆,₉,
U₇,₉, U₇,₁₀ and U₈,₁₀; the residual LP repairs four of these six. The two
remaining cases need one residual serving many closed sets, whose pairwise
intersections are then forced to carry elements (bound (C) of §10.5). The
pair-count cuts of §12.5 express exactly this in linear form, and with them
the LP certifies U₆,₉ (G = −55) and U₇,₁₀ (G = −83) as well.

**Random hard closures (k = 7).** The sampler draws closures near the
uniform ones, where collapse is strongest
(`counterexample_search/residual_lp_dense_sample.py`). It discards closures
with a coloop, which are settled by the coloop corollary (§9): β_{m_i} maps
↑m_i injectively into ↓m_{[k]∖i}, and this avoids ↑m_i when
m_i ≰ m_{[k]∖i}. Four runs of 500 s each gave:
- 81,297 closures with a coloop;
- 37,039 settled by the fibre LP;
- 5,789 settled only by the residual LP;
- **0 settled by neither**.

Every one of the 5,789 was re-certified in exact arithmetic
(`residual_lp_certify.py pickle`). The same experiment with k = 8 (four runs
of 1800 s) gave 39,620 coloop closures, 16,106 settled by the fibre LP,
4,346 settled only by the residual LP, and again **0 settled by neither**.
All 4,346 were also re-certified exactly (`results/residual_lp_samples.txt`).

A hill climb that maximises the residual-LP margin
(`counterexample_search/residual_lp_climb.py`, k = 7) found no closure with
positive margin. These are samples, not a classification. The number of
closure spaces on 7 points is far beyond enumeration.

### 12.3 The punctured stars, for every k  [proof]

The punctured star P_k of §9 has closed sets ∅, the singletons, all S ∋ 0
with |S| ≤ k − 2, and [k]. It defeats every symmetric budget (Theorem 9.2).
It nevertheless has a short closure-determined certificate, read off the
LP duals for k = 7, 8, 9: uniform weight on the non-centre points, and the
β-injections of the triples {0} ∪ P.

**Theorem 12.4.** Let k ≥ 5 and let L be a finite lattice whose Max-J
closure is P_k. Then Σ_{i=1}^{k−1} (2|↑m_i| − n) ≤ 0. So some non-centre
maximal join-irreducible has |↑m_i| ≤ n/2, and Frankl holds for L.

*Proof.* Put m = k − 1 and s(a) = |B(a) ∖ {0}|. Fix a pair P ⊆ [k] ∖ {0}.
- C = {0} ∪ P is closed (|C| = 3 ≤ k − 2).
- R = [k] ∖ C does not contain 0 and has k − 3 ≥ 2 points, so
  cl(R) = R ∪ {0} = [k] ∖ P.

Lemma 2.13 gives |↑m_C| ≤ |↓m_R|. Moreover b ≤ m_R implies
B(b) ⊆ cl(R) = [k] ∖ P. So

  #{a : 0 ∈ B(a), P ⊆ B(a)} ≤ #{b : B(b) ∩ P = ∅}.

Sum over all C(m, 2) pairs P:

  Σ_a [0 ∈ B(a)]·C(s(a), 2) ≤ Σ_a C(m − s(a), 2).

If 0 ∉ B(a), then B(a) is ∅ or a singleton, so s(a) ≤ 1 and C(s(a), 2) = 0.
So the indicator can be dropped, and

  Σ_a [C(s(a), 2) − C(m − s(a), 2)] ≤ 0.

The identity C(s, 2) − C(m − s, 2) = (m − 1)(2s − m)/2 then gives
(m − 1)/2 · Σ_a (2s(a) − m) ≤ 0. Finally,
Σ_a (2s(a) − m) = Σ_{i≥1} (2|↑m_i| − n). ∎

*Remark.* The proof only uses two facts:
- some centre c has every closed set not containing c of size ≤ 1;
- every pair P ∌ c satisfies P ∩ cl([k] ∖ cl(P ∪ c)) = ∅.

Under these two facts the same computation gives Σ_{i≠c} ex_i ≤ 0. The
uncentred version, with all pairs, is Σ_i ex_i ≤ 0 under the T-criterion
for all pairs. This is the mechanism of Corollary 2.11. For k ≥ 6 the
residual LP has the strictly better margin −(2k − 5) on P_k (checked up to
k = 11).

### 12.4 What this means for the programme

All closures examined so far admit **closure-determined weights**:
- every closure with k ≤ 6 (Theorem 2.14, the T-criterion, coloops);
- every uniform closure with k ≤ 10 (§10, §12.2);
- every punctured star (Theorem 12.4);
- every sampled hard closure with k = 7.

This suggests the following.

**Conjecture 12.5 (closure-determined weights).** For every closure space
(𝒞, cl) on [k] with ∅ and all singletons closed, there is a probability
vector λ on [k] such that λ·ex(L) ≤ 0 for every finite lattice L with Max-J
closure (𝒞, cl).

Conjecture 12.5 implies Frankl. It is consistent with §8 and §11. Those
sections refute *rules* that pick one witness, or fixed weights such as
"uniform on W", from the closure alone. Here λ is a mixed strategy chosen
per closure, and the witness i with ex_i ≤ 0 still depends on L.

By LP duality, Conjecture 12.5 fails for a closure exactly when some convex
combination of lattices over it has every ex-coordinate positive. Whether
two lattices with the same Max-J closure can be "glued" into one whose
ex-vector dominates a positive combination of theirs is open. Such a gluing
would make 12.5 equivalent to Frankl closure by closure.

Theorem 12.3 is a sufficient test for 12.5. It is not a proof strategy for
all k as it stands. The closures U₆,₉ and U₇,₁₀ defeat it, which shows that
a further family of inequalities is necessary. §12.5 supplies one: it
covers residuals serving several closed sets at once, and it is bound (C)
of §10.5 in general, linear form. Whether these families suffice for all
closures is the open question.

### 12.5 Pair-count cuts: residuals that serve many closed sets  [proof + computation]

Say that b **serves** C if b = ρ(a) for some non-skeleton a with B(a) = C.
Let K be the set of positive closed sets (w(C) = 2|C| − k > 0); any fixed
class K would do. For a residual b put p_b = #{C ∈ K : b serves C}. For
closed D put:
- T_D = Σ_{C∈K} x(D, C) = Σ_{b : B(b)=D} p_b;
- Q_D = Σ_{b : B(b)=D} p_b(p_b − 1).

**Lemma 12.6.**
1. A residual b serving C is a non-skeleton element with B(b) = D ⊆ C.
   Distinct residuals are distinct elements. So
   #{residuals b with B(b) = D} ≤ f(D) − 1.
2. For every integer q ≥ 1,
   Q_D ≥ 2q·T_D − q(q+1)·(f(D) − 1).
3. Let b serve C ≠ C′ in K, and put Z = C ∩ C′. Then:
   - Z is closed and contains D;
   - cl(C′^c) ⊄ C and cl(C^c) ⊄ C′;
   - e = m_Z ∨ b is a non-skeleton element with B(e) = Z.
4. For fixed C and closed Z ⊆ C, the map b ↦ m_Z ∨ b is injective on the
   residuals serving C.

*Proof.*
1. b ≠ 0 because a ≠ m_C. b is a join of join-irreducibles not below
   m_C, so b ≰ m_C. If b = m_D, then D ⊆ C would give b ≤ m_C.
2. (p − q)(p − q − 1) ≥ 0 for integers p, q, that is,
   p(p − 1) ≥ 2qp − q(q+1). Sum this over the residuals at level D, and
   use part 1 together with −q(q+1) ≤ 0.
3. D ⊆ C ∩ C′ because D = B(b) ⊆ B(a). If cl(C′^c) ⊆ C, then
   b ≤ m_{C′^c} ≤ m_C (Lemma 12.1(2)), which is impossible. Next, e lies
   below both served elements m_C ∨ b and m_{C′} ∨ b, so
   Z ⊆ B(e) ⊆ C ∩ C′ = Z. If e = m_Z, then b ≤ m_Z ≤ m_C.
4. m_C ∨ (m_Z ∨ b) = m_C ∨ b, and the residual of that element is b. ∎

Let M_D(C, Z) be the number of C′ ∈ K ∖ {C} such that:
- C ∩ C′ = Z;
- D is compatible with C′;
- the conditions of part 3 hold.

Let u(D, C, Z) = #{b : B(b) = D, b serves C and some C′ ∈ K with C ∩ C′ = Z}.
Lemma 12.6 gives the **(P) cuts**:

  u(D,C,Z) ≤ x(D,C),   Σ_D u(D,C,Z) ≤ f(Z) − 1,
  Q_D ≤ Σ_{C,Z} M_D(C,Z)·u(D,C,Z),   Q_D ≥ 2q·T_D − q(q+1)(f(D) − 1)  (q ≥ 1),

with new variables u ≥ 0 and Q_D ≥ 0. Theorem 12.3 holds verbatim for the
LP with (P) added (`residual_lp(..., use_pairs=True)`; the certificate is
checked exactly in the same way).

*Why it works.* The secant cuts make Q_D at least about T_D²/N_D. So a few
residuals serving many positive sets must create many pairwise
intersections. Each intersection costs a non-skeleton element of negative
weight. This is the symmetric computation of §10.5(C), now with no symmetry
assumption.

*Remark on the class K.* With K = all closed sets, U₆,₉ is **not**
certified. M then counts partners of negative weight, which inflates the
upper bound on Q_D by a factor of about 4.

**Theorem 12.7.** Let L be a finite lattice whose Max-J closure is U₆,₉ or
U₇,₁₀. Then some maximal join-irreducible satisfies |↑m_i| ≤ n/2. The exact
certificates have G = −55 and G = −83
(`computations/residual_lp_certify.py named`).

This re-proves the last two cases of Theorem 10.6 by a method that does not
use (★) or symmetry. So for every uniform closure with k ≤ 10 there are now
two independent proofs: the charging arithmetic of §10, and exact LP
certificates (with (P) needed only for U₆,₉ and U₇,₁₀).

### 12.6 Uniform closures beyond k = 10, and where the LP stops  [computation + analysis]

For U_{r,k} the residual LP is invariant under S_k. If a lattice gave a
feasible point, averaging over S_k would give an invariant feasible point.
So the LP can be solved on orbit variables:
- f_s;
- X_{d,c} = x(D, C) with |D| = d, |C| = c;
- U_{d,z,c};
- Q_d.

There is one row per constraint orbit, written out by brute force for a
representative (`computations/residual_lp_uniform.py`). It reproduces the
full LP exactly on every case with k ≤ 10:
- −14, −20, −27 for U₅,₇, U₆,₈, U₇,₉;
- −35 for U₈,₁₀;
- with (P): −55 for U₆,₉ and −83 for U₇,₁₀.

For an invariant point the Frankl row is the average of the ex_i. So an
exact certificate G gives Σ_i ex_i ≤ kG < 0, which is AF-max and not just
Frankl.

**Theorem 12.8 (computer-assisted, exact certificates).** Let L be a finite
lattice whose Max-J closure is U_{r,k}, with (r, k) in one of the following
cases:

| k | r |
|---|---|
| 11 | 9, 10 |
| 12 | 9, 10, 11 |
| 13 | 10, 11, 12 |
| 14 | 11, 12, 13 |

Then Σ_i (2|↑m_i| − n) < 0. In particular Frankl holds for L.
(`results/residual_lp_uniform_k11_14.txt`; G = −44, −9, −164, −54, −10,
−219, −65, −11, −285, −77, −12.)

None of these is settled by the bounds (A), (B), (C) of §10.5
(`collapse_charging_uniform.py 12` reports every k = 11, 12 case with a
positive closed set as not settled). Together with Theorem 10.6 and the
trivial range r ≤ ⌊k/2⌋ + 1, the uniform closures with k ≤ 14 that remain
open are:
- U₇,₁₁, U₈,₁₁;
- U₈,₁₂;
- U₈,₁₃, U₉,₁₃;
- U₉,₁₄, U₁₀,₁₄.

These are the closures whose top proper closed sets have size just above
k/2.

**Why the LP fails at U₇,₁₁: the sharing leak.** Normalise f(∅) − 1 = 1000.
The optimal invariant ray has:
- 1000 residuals at level ∅, each serving about 44 of the 462 six-sets;
- about 95 non-skeleton elements on every singleton (rigidity);
- about 20 on every 3-set;
- none on 2-, 4- or 5-sets.

All the forced pairwise intersections are put on 3-sets. The reason is that
an element e at a 3-set Z may be m_Z ∨ b for up to 56 different residuals b,
one for each 6-set C ⊃ Z (uniqueness only forbids two b for the same C).

The structure this ignores: if e = m_Z ∨ b₁ = m_Z ∨ b₂ = …, with b_j serving
C_j ⊃ Z, then β = ρ(e) satisfies β ≥ ⋁ b_j and m_{C_j} ∨ β = m_{C_j} ∨ e. So
β itself pushes Z and **all** the C_j. By Lemma 10.1 every intersection of
the C_j then carries a non-skeleton element m_S ∨ β. These are 4-sets and
5-sets containing Z. If e is shared by all 56 six-sets above Z, this costs
−3·8 − 1·28 = −52 against a gain of +56, before e's own weight −5 and the
cost of β. The extreme sharing that the LP exploits is therefore expensive
in a real lattice.

Turning this into linear cuts needs, for the shared elements, the same
pair-count argument one level up: the residual β of a shared element plays
the role of b. That is the next step. It is the first place where the
recursion of "plan 1" (§11) appears in a concrete, checkable form.

### 12.7 Layered lift counts, and the self-similar sharing ray  [proof + computation]

The sharing leak of §12.6 suggests counting pairs at **every** level, not
only at the residual level. Fix C ∈ K and a non-skeleton a with B(a) = C,
and write φ_a = φ_{ρ(a)} (Lemma 10.1). For closed S ⊊ C put

  y(S, C) = #{a : B(a) = C, a ≠ m_C, φ_a(S) = S}.

For a non-skeleton g with B(g) = S, its **lift set** Lift(g) is the set of
C ∈ K, C ⊋ S, such that a = m_C ∨ g is non-skeleton with B(a) = C and
g = m_S ∨ ρ(a).

**Lemma 12.9.**
1. a ↦ g = m_S ∨ ρ(a) is a bijection from {a counted in y(S, C)} onto
   {g : B(g) = S, C ∈ Lift(g)}. Hence Σ_{C∈K} y(S, C) = Σ_{B(g)=S} |Lift(g)|.
2. If C ≠ C′ ∈ Lift(g) and T = C ∩ C′, then:
   - φ_a(T) = T for a = m_C ∨ g, and likewise for C′;
   - cl(S ∪ C′^c) ⊄ C and cl(S ∪ C^c) ⊄ C′.

   So a pair with S ⊊ T ⊊ C puts a into y(T, C). The pairs with T = S or
   T = C are free.
3. y(D, C) ≥ x(D, C), y(S, C) ≤ f(C) − 1 and y(S, C) ≤ f(S) − 1.

*Proof.*
1. If φ_a(S) = S, then g is non-skeleton (ρ(a) ≰ m_S, since ρ(a) ≰ m_C).
   Also m_C ∨ g = a, so C ∈ Lift(g). Conversely, Lift(g) ∋ C gives a with
   g = m_S ∨ ρ(a) and B(g) = S. The map is injective because a = m_C ∨ g.
2. m_T ∨ ρ(a) = m_T ∨ g lies below both a and a′ = m_{C′} ∨ g, so its B is T.
   For the second claim: ρ(a′) ≤ m_{C′^c} (Lemma 12.1), so
   g ≤ m_{S ∪ C′^c}, while g ≰ m_C.
3. Part 1, together with ρ(a) = m_D ∨ ρ(a) when D = B(ρ(a)). ∎

With R_S = Σ_{B(g)=S} |Lift(g)|(|Lift(g)| − 1), the secant cuts of
Lemma 12.6 apply at every level S:

  R_S ≥ 2q·Σ_C y(S,C) − q(q+1)(f(S) − 1).

Part 2 gives the upper bound

  R_S ≤ Σ_C [ M_free(S,C)·y(S,C) + Σ_{S⊊T⊊C} M(S,T,C)·v(S,T,C) ],
  with v(S,T,C) ≤ min(y(S,C), y(T,C)).

These **(Y) cuts** contain (P): take S = D. They are implemented for uniform
closures (`residual_lp_uniform.py r k 1 1`). Alone they again certify U₆,₉
(G = −55) and U₇,₁₀ (G = −83).

**They do not settle U₇,₁₁, U₈,₁₁ or U₈,₁₂.** The LP's best invariant point
at U₇,₁₁ changes character with scale:
- with f(∅) fixed at 2, 5, 20 or 1001, the maximal average excess is
  negative (about −209, −208, −206, −65);
- with f(∅) = 10⁵ + 1 it is positive (≈ +14,160).

Only these values were tested.

The structure at f(∅) = 1001 is **self-similar sharing**:
- 10³ residuals each serve about 32 six-sets (about 69 per six-set);
- every closed set of size 2 to 5 carries about 4.7 non-skeleton elements;
- every one of them lifts every six-set above it;
- y(T, C) = f(T) − 1 at every level, and all pairs are paid at the next
  level up, where they are again shared.

The (Y) cuts are consistent with this because each level hands its cost to
the level above. At the top level (5-sets inside 6-sets) every pair is
free.

So the residual-LP family, with all cuts found so far, stops at U₇,₁₁. Two
outcomes are possible:
- the self-similar sharing point is far from any real lattice, and a
  further *global* constraint excludes it (one that relates the elements
  at all levels to a single lattice, rather than level by level);
- or it points to genuinely large lattices over U₇,₁₁ with strong collapse.
  Their size would be at least of order 10⁵, which is out of reach of the
  hill climbs of §8 and §11. That would make U₇,₁₁ the natural place to
  look for a counterexample.

Telling these apart is the next concrete problem.

### 12.8 Decoding the U₇,₁₁ failure  [computation, exact]

`computations/residual_lp_decode.py 7 11` computes the maximising recession ray of the S₁₁-reduced LP,
with all cuts (L), (H), (B), (P), (Y). Put f_s = 1 + F_s, drop the constants, and normalise F₀ = 1.
- The average excess per unit along the ray is **1373/9555 > 0**. So the LP fails by scaling, not at a
  finite point.
- The ray was reconstructed exactly from its active set. All 1,479 rows hold in rational arithmetic
  (`candidates/U7_11_ray.json`).
- Per residual: 32 served six-sets (secant tight at q = 31, 32), 0.762 singleton elements, and density
  496/105105 on every closed set of size 2–5. Every such element lifts every six-set above it.
- The β-injection rows (B) are slack throughout. The ray lives entirely in the aggregated "who shares
  which forced element" counts.

The full diagnosis is in `papers/U7_11_DIAGNOSTICS.md`. In short, the LP never sees the actual family
P_b served by one residual. So it misses the sets that confinement (Lemma 10.2) forces from three or
more served sets at once.

### 12.9 U₇,₁₁ settled: the trace bound  [proof + exact computation]

Let U_{r,k} have a single positive size c = r − 1 (that is, 2(c−1) ≤ k < 2c). Put w = 2c − k and
ρ = 2c − k. Let P be a pattern as in Theorem 10.3: c-sets with pairwise intersecting complements.
For C ∈ P, its **traces** are Tr(C) = {C ∩ C′ : C′ ∈ P ∖ C}. Every trace has ρ + 1 ≤ |T| ≤ c − 1,
and a trace of size t carries at most M_t = C(k − c, c − t) members of P.

**Lemma 12.10 (forced subsets are determined by traces).** Let S ⊆ C ∈ P be closed. Then
U_P(S) ∩ C = S, so S lies in every admissible G of Theorem 10.3, in either of these cases:
- |S| ≤ ρ;
- for every x ∈ C ∖ S there is a trace T ∈ Tr(C) with (S ⊆ T and x ∉ T) or (|S ∩ T| ≤ ρ and x ∈ T).

*Proof.* U_P(S) = ⋂_{C′∈P} cl(S ∪ C′^c) ∩ (C′ if S ⊆ C′). The factor of C′ = C gives U_P(S) ⊆ C,
and gives S itself if |S| ≤ ρ (then S ∪ C^c is closed). Now take C′ ≠ C with trace T, and recall that
sets of size ≤ c are closed.
- If S ⊆ C′ and |S| > ρ, then S ∪ C′^c is not closed, so the factor is C′, which removes every
  x ∉ T.
- If |S ∩ T| ≤ ρ, then S ∪ C′^c is closed, and its trace on C is S ∪ (C ∖ C′), which removes every
  x ∈ T ∖ S.

So U_P(S) ∩ C = S as soon as every x ∈ C ∖ S is removed. An admissible G must contain a member of
[S, U_P(S)] = {S}. ∎

Write h(Tr) for the sum of κ(S) = −w(S)/N_S over the forced S ⊊ C, with S ≠ ∅. Then:
- h is monotone in the trace family;
- value(P) ≤ Σ_{C∈P} (w − h(Tr(C))) − k;
- each C has Σ_{T∈Tr(C)} M_|T| ≥ p − 1, where p = |P|.

Hence, with H(m) = min{h(Tr) : Σ_T M_|T| ≥ m},

  **value(P) ≤ p·(w − H(p − 1)) − k.**

**Theorem 12.11.** Let L be a finite lattice whose Max-J closure is U₇,₁₁. Then
Σ_i (2|↑m_i| − n) ≤ W₀ = −2299. In particular Frankl (and AF-max) holds for L.

*Proof.* Theorem 10.3 applies: (★) holds, and W₀ < 0. It remains to show value(P) ≤ 0. Here c = 6,
w = 1, ρ = 1, and M = (5, 10, 10, 5) for trace sizes 2..5.

Since h is monotone, H(m) is attained by a minimal trace family. A minimal family with capacity ≥ m
has at most ⌊m/5⌋ + 1 traces. `computations/trace_bound.py 7 11 exact` enumerates all of them for
m ≤ 11 in exact arithmetic (`results/trace_bound_U7_11.txt`):
- H(0) = 3/14;
- H(m) = 83/126 for 1 ≤ m ≤ 5;
- H(m) = 97/126 for 6 ≤ m ≤ 10;
- H(11) = 25/21 > 1.

So p(1 − H(p−1)) − 11 ≤ −1067/126 for p ≤ 11. For p ≥ 12, H(p−1) ≥ H(11) > 1 gives value ≤ −11. ∎

*Checks.*
- The trace rule was compared with a direct computation of U_P on random patterns: 445 (family, member)
  pairs for U₇,₁₁ and 386 for U₈,₁₂, with 0 mismatches.
- A MILP for H(m), solved independently with HiGHS, reproduces every value.
- Annealing on the exact per-pattern objective never exceeds −8.95. This is consistent with the
  bound −1067/126 ≈ −8.47.

**Consequence for the LP programme.** The U₇,₁₁ ray of §12.8 is a ghost. It is excluded by structure
that Theorem 10.3 already contains but the aggregated LP loses. The "missing inequality" was not a
new lattice axiom: it was the per-residual family view. For non-uniform closures (no (★), no symmetry)
the analogous step would be a per-C trace cut inside the LP.

### 12.10 Sharing is limited by EKR: a sharper collapse charging  [proof]

Theorem 10.3 charges each use of a non-skeleton element e (B(e) = Z) the amount −w(Z)/N_Z, with
N_Z = #{positive C ⊋ Z}. This is sound because the uses of e have distinct sets C. In fact much
more is true: they form a *pattern*.

**Lemma 12.12 (shared uses are compatible).** Let e be an element with B(e) = Z, and let
(b₁, C₁), (b₂, C₂) be two uses of e. So Cⱼ ∈ P_{bⱼ}, Z ⊊ Cⱼ and e = m_Z ∨ bⱼ. Then
cl(C₂^c) ⊄ C₁ (and, symmetrically, cl(C₁^c) ⊄ C₂).

*Proof.*
- If b₁ = b₂, this is the defining property of P_{b₁} (§10.1).
- Otherwise, m_{C₁} ∨ b₂ = m_{C₁} ∨ m_Z ∨ b₂ = m_{C₁} ∨ e = m_{C₁} ∨ b₁ =: a. This a is the element served
  by b₁ at C₁. Since b₁ ≰ m_{C₁}, a ≠ m_{C₁}.
- Since b₂ serves C₂, b₂ ≤ m_{C₂^c} = m_{cl(C₂^c)}.
- If cl(C₂^c) ⊆ C₁, then b₂ ≤ m_{C₁}, and a = m_{C₁} ∨ b₂ = m_{C₁}. This is a contradiction. ∎

So the sets C of all uses of e form a pairwise compatible family of positive closed sets strictly
containing Z. Let

  N*_Z = the maximum size of such a family (or any upper bound for it).

The charge −w(Z)/N*_Z per use is then still sound: e receives at most N*_Z · (−w(Z))/N*_Z = |w(e)|.

**Remark 12.12′ (sharers have one closure above Z)** [proof]. If e = m_Z ∨ b₁ = m_Z ∨ b₂, then for every
S ⊇ Z:

  m_S ∨ b₁ = m_S ∨ m_Z ∨ b₁ = m_S ∨ e = m_S ∨ b₂.

So φ_{b₁} = φ_{b₂} on ↑Z. By Lemma 10.2 applied to each sharer, this common closure is confined by every
set C of every sharer's pattern: φ(S) ⊆ U_{P_{b₁} ∪ P_{b₂} ∪ …}(S) for S ⊇ Z.

Heavy sharing at a low Z therefore forces large confined families above Z for *every* sharer. This is
the multi-residual effect that §12.11 shows is needed for k ≥ 15. It is not yet turned into a
criterion.

**Theorem 12.13 (sharpened collapse charging).** Theorem 10.3 holds verbatim with N_Z replaced by
N*_Z in c′_P.

**Uniform closures.** For U_{r,k} the complement of a positive C ⊋ Z is a closed (k−c)-set in the
(k−|Z|)-set [k]∖Z. Compatibility says exactly that these complements pairwise intersect. By EKR, layer
by layer,

  N*_Z ≤ Σ_{c positive, c > |Z|} ( C(n−1, s−1) if n ≥ 2s, else C(n, s) ),  with n = k − |Z| and s = k − c.

There is a gain at level |Z| exactly when n ≥ 2s for some positive size c, that is, when
|Z| ≤ 2c − k = w(C). There the gain is a factor of at least n/s ≥ 2 on that layer. For example, at U₉,₁₄:

| |Z| | N_Z | N*_Z |
|---|---|---|
| 1 | 1716 | 792 |
| 2 | 924 | 462 |
| ≥ 3 | N_Z | N_Z |

(`computations/trace_bound_general.py`, function `Nstar`.)

### 12.11 Where collapse charging stops: sunflowers  [proof (exact computation, two programs)]

The **sunflower** S(t) of a uniform closure U_{r,k} (c = r − 1) is the pattern of all c-sets that
contain a fixed t-set T. Its complements are (k−c)-subsets of the (k−t)-set [k]∖T, so they pairwise
intersect whenever k − t < 2(k − c). Then S(t) is a pattern with p = C(k−t, c−t) members.

**Proposition 12.14 (limits of Theorems 10.3 and 12.13).** The following values are exact. In every
case G0 is admissible, so value(P) = V(P). They were computed twice: by `family_value_exact.py`, which
computes U_P directly, and by an independent labelled-trace program.

| closure | sunflower | p | value with N_Z (Thm 10.3) | value with N*_Z (Thm 12.13) |
|---|---|---|---|---|
| U₉,₁₄ | t = 6 | 28 | **+212/429** | −108/11 |
| U₉,₁₅ | t = 6 | 36 | +27/11 | **+15/11** |
| U₁₀,₁₅ | t = 7 | 28 | +190193/12870 | **+31831/3762** |
| U₁₀,₁₆ | t = 7 | 36 | +22056/715 | **+3648/143** |
| U₁₀,₁₇ | t = 7 | 45 | +3435/286 | **+150/13** |
| U₁₁,₁₇ | t = 9 | 8 | +21383/7293 | **+3378/1573** |

Consequences:
- The hypothesis of Theorem 10.3 is **false** for U₉,₁₄. The EKR sharpening (Lemma 12.12) repairs this case.
- For k ≥ 15 even the sharpened criterion fails, already for sunflowers. U₁₁,₁₇ fails with a sunflower
  of only 8 sets.

This is a statement about the **method**, not a counterexample. Theorem 10.3 bounds Σ ex by W₀ plus a
sum over residuals. A positive value(P) only means that a lattice whose residuals all looked like P
*and* shared their low elements perfectly would beat the bound.

In every case the cheap forced sets are the small ones (|Z| ≤ ρ + 1). They are charged −w(Z)/N*_Z per
use, which assumes that one element at Z is shared by a compatible family of N*_Z uses. In a
sunflower world those uses come from many residuals with *different* cores. Bounding how such
residuals can coexist needs a new ingredient: a global (multi-residual) argument, not a per-residual
one.

*Update.* §12.14 supplies this ingredient: the twin lemma (Lemma 12.17) together with exact
denominators (Lemma 12.16). With them four of the five sunflowers above have negative value (Theorem 12.18); U₁₀,₁₇ stays positive. So
Prop. 12.14 is mostly an obstruction for Theorem 12.13, not for collapse charging as such.

### 12.12 U₈,₁₁, U₈,₁₂, U₈,₁₃ settled  [proof + computation, two solvers]

**Labelled trace bound.** This is the argument of §12.9 for any set of positive sizes. For C ∈ P, its
labelled traces are (C ∩ C′, |C′|). With ρ(c′) = r − 1 − k + c′, a closed S ⊊ C (S ≠ ∅) is forced if:
- |S| ≤ ρ(|C|); or
- some trace (T, c′) has S ⊆ T and |S| ≤ ρ(c′); or
- every x ∈ C∖S is cut. Here (T, c′) cuts x if (S ⊆ T, |S| > ρ(c′), x ∉ T) or (S ⊄ T, |S ∩ T| ≤ ρ(c′), x ∈ T).

The proof is that of Lemma 12.10: S ∪ C′^c is closed iff |S ∩ C′| ≤ ρ(c′).
`computations/trace_rule_check.py` compares this rule with U_P computed directly on random patterns of
U₇,₁₁, U₈,₁₁, U₈,₁₂, U₉,₁₃ and U₉,₁₄. Over 316,202 (pattern, C, S) triples there are 0 mismatches.

A labelled trace (T, c′) with |T| = t carries at most M = C(k−c, c′−t) partners, and exists only if
t ≥ c + c′ − k + 1. Put H_c(m) = min h over labelled trace families of capacity ≥ m. Then

  value(P) ≤ p · max_c (w_c − H_c(p−1)) − k.

H_c is monotone, so a grid of p values with interval upper ends suffices. The denominators are N*_Z
(Theorem 12.13).

**Theorem 12.15.** Let L be a finite lattice whose Max-J closure is U₈,₁₁, U₈,₁₂ or U₈,₁₃. Then
Σ_i (2|↑m_i| − n) ≤ W₀ < 0. In particular Frankl's conjecture and AF-max hold for L.

*Proof.* Uniform closures satisfy (★), and W₀ < 0. The hypothesis of Theorem 12.13 holds with these
bounds:

| closure | max_P value(P) ≤ |
|---|---|
| U₈,₁₁ | −9859/910 |
| U₈,₁₂ | −35/3 |
| U₈,₁₃ | −49/20 |

∎

*Verification* (`computations/results/trace_bound_ekr.txt`):
- `trace_bound_cpsat.py`: CP-SAT, integer arithmetic. Every κ is scaled by the lcm of the denominators,
  and every solve ended with status OPTIMAL, so every H is exact.
- `trace_bound_general.py`: HiGHS MILP, built separately, on the same grid. It agrees on every row.
- `trace_bound_exact.py`: U₈,₁₂ by exhaustive enumeration of minimal trace families in Fractions,
  which gives −35/3. It also re-derives U₇,₁₁: −215/21 with N*_Z, and −1067/126 with N_Z, as in
  Theorem 12.11.

**Status of the uniform closures with k ≤ 14.** Proved:
- k ≤ 10 (§10.5);
- the residual LP cases of Theorem 12.8;
- U₇,₁₁ (Theorem 12.11);
- U₈,₁₁, U₈,₁₂, U₈,₁₃ (Theorem 12.15).

Open: **U₉,₁₃, U₁₀,₁₄**. (U₉,₁₄ is settled in §12.15, Theorem 12.19.) For U₉,₁₄ the plain trace bound gives only +593/55. Its cheapest trace
families put the partners of C in a few small traces (|T| = 3), and such partners meet *each other* in
7-sets. The two-level "star bound" (`star_bound.py`) is designed to exploit this.

### 12.13 Certificate mining: explicit weights  [computation, exact; conjecture]

Plan phase 4 asks whether the certificates λ can be *written down* instead of solved for. The test
is `computations/certificate_mining.py`:
- fix λ by a formula;
- find multipliers for (H) and (B) by an LP;
- round them;
- check in Fractions that λ·ex ≤ G < Σλ on the whole residual-LP polytope (`exact_recipe`).

**Why uniform weights fail, when they do.** Call a closed set C ≠ [k] **free** if C ⊆ cl([k]∖C).

Then I(D) ∋ C for Z = ∅, so no (H) row bounds f(C). This is not an artefact of the LP: the elements
above m_C with B = C need not be limited by anything, and this is exactly the mechanism of the
AF-max counterexample of §6.

In every sampled closure where uniform weights fail, the recession ray of the uniform objective sits
on a single *free positive* closed set (e.g. a 4-set for k = 7).

**Free-set recipe.** Let J₀ be the smallest set (lexicographically first) such that every free closed
C has 2|C ∖ J₀| ≤ k − |J₀|. Put λ = 1 on [k] ∖ J₀ and 0 on J₀. Results (exact; `results/certificate_recipes.txt`):

| sample | closures | uniform (J₀ = ∅) | one point dropped | not certified |
|---|---|---|---|---|
| k = 7 residual-only | 738 | 725 | 13 | 0 |
| k = 8 residual-only | 640 | 636 | 4 | 0 |

The recipe also certifies:
- LC_W (J₀ = {1, 2, 3}, G = −18);
- U₅,₇, U₆,₈, U₇,₉, U₈,₁₀ (uniform).

**Hitting-set recipe.** The punctured stars are not free-set cases: uniform weights fail there, and
§9.2 shows no symmetric budget works. Let J₀ be a minimum hitting set of the (★)-defects
C ∩ cl([k]∖C) of the positive closed sets C. This certifies P₅…P₉ with J₀ = {centre}, which is exactly
the weight of Theorem 12.4. On generic k = 7 closures it over-corrects, so it is a second formula, not
a replacement.

**Conjecture 12.5-R** [conjecture]. For every coloop-free closure that the residual LP certifies, one
of these explicit 0/1 weight vectors certifies it. Combined with a proof that the residual LP
certifies every coloop-free closure, this would be a purely combinatorial route to Conjecture 12.5.

*Open:* the uniform closures of the blacklist are not certified by the LP with any weights. There
the obstacle is the LP itself (§12.8, §12.11), not the choice of λ.

### 12.14 Twins: the sunflower obstruction is removed  [proof + computation, two programs]

Prop. 12.14 charges every small Z ∈ G0 as if its element e_Z = m_Z ∨ b were shared by N*_Z uses. This
section shows that heavy sharing has a price that the per-residual criterion can see. Sharing forces
the one-point extensions of Z into G_b unless the sharing family has a rigid "twin" structure, and
that structure caps the family far below N*_Z.

**Lemma 12.16 (exact denominators).** For Z ∈ G_b with w(Z) < 0, let F_Z be the family of the sets C of
all uses of e_Z = m_Z ∨ b. Then:
- they are distinct (§10.3, uniqueness);
- P_b^Z ⊆ F_Z, and |F_Z| ≤ N*_Z;
- every C″ ∈ F_Z is positive, closed and ⊋ Z;
- (iii) cl(C₂^c) ⊄ C″ for **every** C₂ ∈ P_b. The proof of Lemma 12.12 uses only that b serves C₂ and
  that m_Z ≤ m_{C″}; C₂ ⊇ Z is not needed.

Charging e_Z the amount −w(Z)/|F_Z| per use distributes exactly |w(e_Z)|. So Theorem 10.3 holds with
b paying

  cost_b = Σ_{Z ∈ G_b, w(Z)<0} −w(Z) |P_b^Z| / |F_Z|,

and each forced Z pays at least κ(Z) := −w(Z)|P^Z|/N*_Z. Here G_b is the family of φ_b-closed sets
(Lemma 10.1). ∎

**Lemma 12.17 (twin lemma).** Let Z ∈ G_b and let y ∉ Z be such that S = Z ∪ {y} is closed and
U_P(S) ≠ S. Put X(S) = U_P(S) ∖ S and ρ(c) = r − 1 − k + c (uniform closure). If S ∉ G_b, then some
**witness** x ∈ X(S) satisfies, for every C″ ∈ F_Z:
- (a) if y ∈ C″, then |S| > ρ(|C″|) and x ∈ C″;
- (b) if y ∉ C″ and |Z| ≤ ρ(|C″|), then x ∉ C″.

In particular, on every layer with ρ(c″) ≥ |Z|, x and y are **twins** in F_Z (y ∈ C″ ⇔ x ∈ C″). On the
other layers, y ∈ C″ ⇒ x ∈ C″.

*Proof.*
- By Remark 12.12′, every sharer b′ of e_Z has φ_{b′} = φ_b on ↑Z.
- Lemma 10.2 for the sharer owning C″ gives φ_b(S) ⊆ U_{C″}(S) = cl(S ∪ C″^c) ∩ (C″ if S ⊆ C″).
- S ∪ C″^c is closed iff |S ∩ C″| ≤ ρ(|C″|).
- If y ∈ C″, then S ⊆ C″, and U_{C″}(S) is either S (when |S| ≤ ρ) or C″. The latter excludes every
  x ∉ C″.
- If y ∉ C″, then S ∩ C″ = Z, and U_{C″}(S) is either S ∪ C″^c (when |Z| ≤ ρ) or [k]. The former
  excludes every x ∈ C″ ∖ S.
- If every x ∈ X(S) were excluded by some C″, then φ_b(S) ⊆ U_P(S) ∩ ⋂ U_{C″}(S) = S. Since φ_b is
  extensive, S ∈ G_b. ∎

**Twin bound.** Let E(S) = {Z ∈ G0 : S = Z ∪ {y}} and m(S) = |E(S)|. If F_Z admits no witness for S,
then S is forced, and then it costs ≥ κ(S). Split κ(S) equally over E(S). This gives

  value(P) ≤ Σ w − k − Σ_{Z ∈ G0} cost_Z,

where

  cost_Z = min over structures σ of  A_Z / min(N*_Z, Nmax(Z, σ)) + Σ_{S forced in σ} κ(S)/m(S),

with A_Z = −w(Z)|P^Z|. Here:
- σ chooses, for each one-point extension S of Z, either "forced" or a witness x ∈ X(S);
- Nmax(Z, σ) is the maximum size of a pairwise compatible family of admissible C″ ⊋ Z, positive and
  closed, satisfying (iii) and (a), (b).

In the sunflower cases the conflict graph (C₁ ∪ C₂ = [k]) is a perfect matching between complementary
sets in [k] ∖ Z. This is checked, not assumed. So Nmax is an exact count.

**Theorem 12.18 (four sunflower obstructions removed).** With the twin bound, the following sunflowers of
Prop. 12.14 have negative value:

| closure | sunflower | value (Thm 12.13) | twin bound |
|---|---|---|---|
| U₉,₁₅ | t = 6 | +15/11 | **−1932/143** (≈ −13.51) |
| U₁₀,₁₅ | t = 7 | +31831/3762 | **−6423699/122056** (≈ −52.63) |
| U₁₀,₁₆ | t = 7 | +3648/143 | **−1784/143** (≈ −12.48) |
| U₁₁,₁₇ | t = 9 | +3378/1573 | **−2261746/514371** (≈ −4.40) |

Two further rows:
- U₉,₁₄ (t = 6): −108/11 → −766/11.
- **U₁₀,₁₇ (t = 7): +150/13 → +1253/286 ≈ +4.38. This is still POSITIVE** (`twin_bound.py`; the
  `twin_verify.py` run is pending).

So the twin bound does not remove every sunflower obstruction. U₁₀,₁₇ stays obstructed for the
bound as stated. Two losses are known:
- κ(S) is split equally over E(S), although an unforced S needs **one common** witness for all Z ∈ E(S);
- only one-point extensions are used.

Two programs:
- `twin_bound.py`: every Z ∈ G0 separately; the case formulas (a), (b); bitset counts; enumerates all
  structures.
- `twin_verify.py`: one Z per orbit of Sym(T) × Sym([k]∖T); exclusion computed from U_{C″}(S)
  literally; compatibility from the definition for all pairs; per set of forced extensions, the
  maximum family is found by CP-SAT (status OPTIMAL required).

They agree exactly on all four rows of the table.

*Hand check for U₁₁,₁₇.* The orbit (|Z ∩ T|, |Z ∖ T|) = (3, 0) alone suffices. Here:
- A_Z = 11·8 = 88 and N*₃ = 1716 + 3003 = 4719;
- the six extensions S = Z ∪ {y}, y ∈ T ∖ Z, have κ(S) = 9·8/3003 and m(S) = 4.
- Forcing all six costs 88/4719 + 6·18/3003 = 164/3003, against a baseline of 56/3003.
- One twin pair {y, x} already caps the family at 792 + 1419 = 2211, giving cost ≥ 88/2211 + 4·18/3003
  > 164/3003.
- The minimum over all 6⁶ structures is the all-forced one (both programs).

So the 84 sets of this orbit add 84 · 108/3003 = 9072/3003 ≈ 3.02 > 3378/1573 to the cost.

**What this does and does not prove.** It removes four of the five obstructions of Prop. 12.14; U₁₀,₁₇ remains. The
"multi-residual" ingredient that §12.11 asked for is Remark 12.12′ in the quantitative form of
Lemma 12.17. It does **not** yet prove the criterion for all patterns of any closure with k ≥ 15. That
needs the twin bound inside the trace/star relaxation (or an enumeration of patterns), which is open.

### 12.15 U₉,₁₄ settled: the star bound by exact profiles  [proof + computation, two programs]

**Setting.** U₉,₁₄ has one positive size, c = 8 (w = 2). Let P be a pattern with p members.
- Two members C, C′ have C ∪ C′ ≠ [14], so |C ∩ C′| ≥ 3.
- Every other member is a **partner** of C in the labelled trace (T, 8) with T = C ∩ C′, |T| ∈ {3, …, 7}.
- A trace of size t carries at most M_t = C(6, 8 − t) partners.

Write h_C for the κ-cost of the proper subsets of C forced by P (via the trace rule, §12.12). Then

  value(P) ≤ Σ_C (2 − h_C) − 14 = 2p − 14 − Σ_C h_C.

**Star identity.** For any α ∈ [0, 1] and β = (1 − α)/(p − 1),

  Σ_C h_C = Σ_C [ α h_C + β Σ_{C′ ≠ C} h_{C′} ],

because every member C′ occurs as a partner of exactly p − 1 members.

**Partner costs.** Fix C with trace family Φ and n_j partners in trace j (Σ n_j = p − 1). The partners
in one trace class (T, 8) meet each other in T ∪ (A′ ∩ A″). h is monotone under adding members, so the
partners of class j together cost at least

  G_{y(j)}(n_j) = min over n_j distinct partners of the class of Σ h(partner in the family {C} ∪ class).

The classes are disjoint, so Σ_{C′≠C} h_{C′} ≥ Σ_j G_{y(j)}(n_j).

Hence Σ_C h_C ≥ p·I(p), with

  I(p) = min_{Φ, n} [ α h(Φ) + β Σ_j G_{y(j)}(n_j) ],

and value(P) ≤ p(2 − I(p)) − 14. So value(P) ≤ 0 as soon as I(p) ≥ 2 − 14/p.

**Splitting by q = |Φ|** (all lower bounds, Fractions):
- **q ≤ 6:** every type profile τ (a_t traces of size t) gives α h_min(τ) + β G_opt(τ, p). Here h_min is
  the exact minimum of h over families with profile τ, and G_opt is the exact minimum of Σ G over n_j ∈ [1, M_t]
  with Σ n_j = p − 1.
- **q = 7:** α h₇ + β Gmin₇(p), where h₇ = 2341/1155 is the minimum of h over 7 traces and Gmin₇ is the exact
  minimum of Σ G over 7 traces.
- **q ≥ 8:** α h₈ + (1 − α) g_min. This uses h monotone (h₈ = 11/5) and G_t(n) ≥ n·g_min, with
  g_min = 155/154.

**Theorem 12.19.** Let L be a finite lattice whose Max-J closure is U₉,₁₄. Then
Σ_i (2|↑m_i| − n) ≤ W₀ < 0. In particular Frankl's conjecture and AF-max hold for L.

*Proof.* (★) holds, and W₀ < 0. Every pattern has value(P) ≤ 0:
- p ≤ 25 and p ≥ 48: by the plain trace bound (Thm 12.15 method; `results/trace_bound_ekr.txt`,
  CP-SAT and HiGHS). The worst case is −8/77.
- 26 ≤ p ≤ 47: by the split above, with α ∈ {a/b : b ≤ 12} chosen per p (`results/star_u9_14.txt`). The
  worst case is **value ≤ −95/11**, at p = 28. The bound is not binding anywhere: I(p) ≥ 1.805 against targets ≤ 1.703.

Theorem 12.13 applies. ∎

*Verification.*
- `star_final.py`: G tables by `star_bound.G_table` (trace rule); h_min by CP-SAT in integers. 459 of 461
  profiles are OPTIMAL; the other 2 use the proven bound. h₇ and h₈ are OPTIMAL.
- Independent check (`results/star_u9_14_verify.txt`):
  - `star_verify.py` recomputes the G tables from the definition, with direct closure computations
    U_{P′} instead of the trace rule. They are **identical** for t = 3, …, 7.
  - With these tables and separately written min-plus convolutions, it derives the lower bound each of
    the 440 feasible profiles (q ≤ 6) needs (α per p taken from `star_final.py` as a parameter), and
    the needs for the tail: h₇ ≥ 1.7427 and h₈ ≥ 1.7654.
  - Each requirement is then proved on an independently written cut model of the labelled trace rule.
    `star_verify_cp.py` (CP-SAT, integers) proves all 440, with 0 failures; the merge reports missing 0.
    `star_verify.py` (HiGHS) confirmed part of them before it was stopped. h₇ = 2341/1155 and h₈ = 11/5
    are OPTIMAL in the independent model, so they agree with program 1 exactly.
  - Caveat: both programs use CP-SAT as solver for most profiles; the models and all other code are
    separate. The G tables, which carry the partner costs, were checked by a method that uses no solver.

**The earlier diagnosis, corrected.** With the catch-all α·h₆ (no partner cost for |Φ| ≥ 6), the star
bound stayed positive on p ∈ [26, 47]. Its minimising 6-trace family

  {3,5,6}, {3,5,7}, {3,6,7}, {5,6,7}, {3,5,6,7}, {0,1,2,3,4,6,7}

has mutually incompatible partners at full capacity. Its compatible realisations have exact values
−198596/1155, −451097/2310 and −8227/35 (p = 26, 30, 36).

Partner cross-compatibility is a valid extra constraint. For traces with T₁ ∪ T₂ = C, the missing sets in
C^c are cross-intersecting, so n₂ ≤ f_{a,b}(n₁) (`star_q6.py`, exact tables). It turned out **not to be
needed**: once each profile with ≤ 6 traces is solved exactly and h₇, h₈ are used for the tail, no 6-trace
profile comes near the target (0 of 210 below it for p = 26, 36, 47 and every α tried). The gap was in
the catch-all, not in the model.

---

## 13. Global theory: fibre calculus, fibre products and the tropical limit  [proof + computation + conjecture]

§§9–12 work closure by closure and residual by residual. Each result there is, in the end, one
**linear inequality in the fibre sizes** N(Z) = #{x ∈ L : B(x) = Z}, valid for every lattice with a given
Max-J closure 𝒞. This section stops eliminating closures one at a time and studies the object those
inequalities describe: the set

  R(𝒞) = { N_L : L a finite lattice with Max-J closure 𝒞 }  ⊆  ℤ_{≥1}^𝒞

of realisable fibre vectors. Its main new feature is that it is a **multiplicative semigroup**
(Theorem 13.2). That has four consequences:
1. every valid inequality comes with infinitely many power-sum versions and a max-plus ("tropical")
   version, for free (Theorem 13.3);
2. one small lattice with a bad *top family* would give infinitely many counterexamples, of unbounded size
   (Theorem 13.7);
3. it gives a finite, checkable test for when the closure-determined-weights paradigm of §12 must fail
   (§13.7);
4. it leads to a crisp global conjecture, top-fibre avoidance (H1), proved for distributive lattices and
   for lattices with one non-maximal join-irreducible, and verified on all 19,199,439 lattices with
   n ≤ 14 (§13.5, §13.6).

Throughout, L is a finite lattice, J = J(L), M = {m₁, …, m_k} = Max(J), and J₀ = J ∖ M. As before,
B(x) = {i : m_i ≤ x}, m_S = ⋁_{i∈S} m_i, cl(S) = B(m_S), σ_i(Z) = +1 if i ∈ Z and −1 otherwise, and
ex_i(L) = 2|↑m_i| − n.

### 13.1 Fibre calculus  [proof]

**Proposition 13.1.**
1. *(Adjunction.)* m_S ≤ x ⇔ S ⊆ B(x). Hence:
   - B preserves meets, B(x ∧ y) = B(x) ∩ B(y), and B(⊤) = [k];
   - S ↦ m_S turns closures of unions into joins, m_{cl(S∪T)} = m_S ∨ m_T;
   - the image of B is exactly the family 𝒞 of closed sets.
2. Singletons are closed, and B(j) = ∅ for every j ∈ J₀.
3. Each fibre F_Z = B⁻¹(Z) is closed under meets, convex, and an initial segment of ↑m_Z, with least
   element m_Z. So N(Z) ≥ 1, and N([k]) = 1.
4. Every x satisfies x = m_{B(x)} ∨ γ(x), where γ(x) = ⋁(J₀ ∩ ↓x). Moreover
   L is atomistic (J = M) ⇔ N ≡ 1 ⇔ N(∅) = 1.
5. |↑m_i| = Σ_{Z∋i} N(Z), n = Σ_Z N(Z), and ex_i(L) = Σ_Z N(Z) σ_i(Z).

*Proof.*
1. m_S ≤ x iff m_i ≤ x for every i ∈ S. The rest is formal for a Galois connection.
2. If m_l ≤ m_i, then l = i, since both are maximal in J. If j ∈ J₀, then j < m_i for some i. So
   m_l ≤ j would give m_l < m_i, which is impossible.
3. B(x ∧ y) = Z ∩ Z for x, y ∈ F_Z. If m_Z ≤ y ≤ x ∈ F_Z, then Z ⊆ B(y) ⊆ B(x) = Z. An element above all
   the m_i is above ⋁M = ⊤.
4. The join-irreducibles below x are the m_i with i ∈ B(x), together with J₀ ∩ ↓x. If J₀ ≠ ∅, then ⊥ and
   any j ∈ J₀ are two elements of F_∅.
5. Clear. ∎

So a lattice "is" its closure 𝒞 together with the fibre vector N_L. Frankl for L says that some
coordinate of ex(N) = (Σ_Z N(Z) σ_i(Z))_i is ≤ 0.

### 13.2 Fibre products  [proof; machine-checked by two programs]

**Theorem 13.2 (fibre product).** Let L₁ and L₂ be finite lattices with the same Max-J closure (𝒞, cl)
on [k], after labelling. Put

  L = L₁ ×_𝒞 L₂ = { (x, y) ∈ L₁ × L₂ : B₁(x) = B₂(y) },

ordered componentwise. Then L is a lattice, and:
1. its maximal join-irreducibles are exactly m_i = (m¹_i, m²_i), with B_L(x, y) = B₁(x) = B₂(y). Its
   Max-J closure is (𝒞, cl), and J(L) = M ⊔ (J₀(L₁) × {⊥}) ⊔ ({⊥} × J₀(L₂));
2. N_L(Z) = N₁(Z)·N₂(Z) for every Z ∈ 𝒞. So R(𝒞) is closed under coordinatewise multiplication, and it
   contains the all-ones vector (the skeleton);
3. for b = (x, y) in the fibre over ∅, the residual closure of Lemma 10.1 is φ_b = φ_x ∨ φ_y, i.e.
   G_b = G_x ∩ G_y.

*Proof.*
- **Lattice.** (⊤, ⊤) ∈ L. Componentwise meets stay in L, because B₁(x ∧ x′) = B₁(x) ∩ B₁(x′) =
  B₂(y) ∩ B₂(y′) = B₂(y ∧ y′). A finite meet-semilattice with a top element is a lattice.
- **The elements m_i.** (x, y) ≥ (m¹_i, m²_i) ⇔ i ∈ B₁(x). For S ⊆ [k], the pair (m¹_S, m²_S) lies in L,
  since both coordinates have B = cl(S). It is the least upper bound in L of {m_i : i ∈ S}. So m_S has
  B = cl(S).
- **Generators.** Every (x, y) ∈ L is the join in L of
  E(x, y) = {m_i : i ∈ B₁(x)} ∪ {(j, ⊥) : j ∈ J₀(L₁), j ≤ x} ∪ {(⊥, j′) : j′ ∈ J₀(L₂), j′ ≤ y}.
  - These elements are in L, by Prop. 13.1(2), and they lie below (x, y).
  - Any upper bound (u, v) in L has u above every join-irreducible below x, so u ≥ x; likewise v ≥ y.
  - Hence every join-irreducible of L lies in M_L ∪ (J₀(L₁) × {⊥}) ∪ ({⊥} × J₀(L₂)). Each (j, ⊥) is
    join-irreducible: the elements below it are the (u, ⊥) with u ≤ j, and j has one lower cover. Each
    (j, ⊥) lies strictly below some m_i (take j < m¹_i).
- **Each m_i is join-irreducible.**
  - Let (u, v) < m_i. Then B₁(u) ⊆ {i}. If B₁(u) = {i}, then u = m¹_i and v = m²_i, which is not strict.
    So u ≤ c₁, the unique lower cover of m¹_i, and v ≤ c₂ likewise.
  - B₁(c₁) = ∅ = B₂(c₂), so (c₁, c₂) ∈ L, and it is the unique lower cover of m_i.
  - No join-irreducible lies strictly above m_i, since (j, ⊥) has B = ∅.
  - So M_L = {m_i}. That proves (1), and (2) follows from F_Z(L) = F_Z(L₁) × F_Z(L₂).
- **Residual closures (3).** Let W = B_L(m_S ∨ b), and let W₀ be the least set containing S that is
  fixed by both φ_x and φ_y.
  - The pair (m¹_{W₀} ∨ x, m²_{W₀} ∨ y) has both B-values W₀, so it lies in L. It bounds m_S and b, so
    W ⊆ W₀.
  - Conversely m_S ∨ b = (u, v) with u ≥ m¹_W ∨ x. So φ_x(W) ⊆ W, and likewise φ_y(W) ⊆ W. Hence
    W ⊇ W₀. ∎

*Machine check.* Two programs with no shared code:
- `computations/fibre_product_check.py` builds L₁ ×_𝒞 L₂ as a poset of pairs. It checks by brute force:
  - meets and joins exist;
  - the maximal join-irreducibles, the Max-J closure and the fibres;
  - G_b = G_x ∩ G_y for every b.
- `computations/fibre_product_check2.py` rebuilds the same object as an amalgamated closure system on
  M ⊔ J₀(L₁) ⊔ J₀(L₂). It computes join-irreducibles set-theoretically and compares n and the fibres.
- Run on 222 fibre products, built from 1,500 random lattices over 59 closures: fibre squares, and pairs
  of different lattices with the same closure, k ≤ 5, n up to 47. All agree.
- Mutation test: when the labelling of L₂ is cyclically shifted, program 2 detects the change in 199 of
  215 cases. The rest are automorphisms of the closure.

### 13.3 The tensor-power trick  [proof]

For N ∈ R(𝒞), the t-fold fibre power L^{×t} realises N^t (coordinatewise). Let
K(𝒞) = { Σ_j a_j log N_j : N_j ∈ R(𝒞), a_j ∈ ℚ_{≥0} }. For u ∈ K(𝒞) with u ≠ 0, let
A(u) = argmax_Z u(Z) be its **top family**. For a single non-atomistic L, its top family is
A(L) = argmax N_L. It never contains [k], because N([k]) = 1 < max N.

**Theorem 13.3.** Suppose Σ_Z c(Z) N(Z) ≤ d holds for all N ∈ R(𝒞), with real c(Z) and d. Then:
- (a) *(products)* Σ_Z c(Z) N₁(Z)⋯N_r(Z) ≤ d for all N_j ∈ R(𝒞). In particular the power sums satisfy
  Σ_Z c(Z) N(Z)^t ≤ d for every t ≥ 1.
- (b) *(tropical limit)* Σ_{Z∈A(u)} c(Z) ≤ 0 for every u ∈ K(𝒞) with u ≠ 0. In particular this holds for
  the top family of every non-atomistic lattice over 𝒞.

*Proof.*
- (a) Apply the hypothesis to the fibre product of the L_j.
- (b) Write u = (1/q) Σ p_j log N_j with integers p_j ≥ 0 and q ≥ 1, and put P = Π N_j^{p_j} ∈ R(𝒞).
  Then u ≥ 0, u([k]) = 0 and u ≠ 0, so u* = max u > 0.
- By (a), Σ_Z c(Z) e^{tq·u(Z)} ≤ d for all t. Divide by e^{tq·u*}: Σ_{A(u)} c(Z) + o(1) ≤ d·e^{−tq·u*} → 0. ∎

**Corollary 13.4 (max-injection).** In every lattice, for C, Z′ = cl(C^c) and Y as in Lemma 2.13:

  max { N(C′) : C′ ⊇ C, C′ ∩ Z′ ⊆ Y }  ≤  max { N(C″) : C″ ⊆ Y }.

For every top family A, the count is also controlled:
#{C′ ∈ A : C′ ⊇ C, C′ ∩ Z′ ⊆ Y} ≤ #{C″ ∈ A : C″ ⊆ Y}. In particular N(C) ≤ max_{D ⊆ C∩cl(C^c)} N(D).

*Proof.* Lemma 2.13 for L^{×t} gives Σ_U N^t ≤ Σ_D N^t ≤ |D|·max_D N^t. Take t-th roots and let
t → ∞. The count is Theorem 13.3(b) with c = 1_U − 1_D. ∎

The sum form of Lemma 2.13 only bounds N(C) by a *sum* of fibres. The max form says that no fibre can
beat every fibre it injects into, which is a genuinely new constraint.

**Corollary 13.5 (tropical shadows of the results of §§10–12).**
- If Σ_i ex_i(L) ≤ W₀ for every L over 𝒞 (the conclusion of Theorems 10.3, 12.13, 12.18, 12.19), then:
  - Σ_Z N(Z)^t w(Z) ≤ W₀ for every t ≥ 1;
  - Σ_{Z∈A} w(Z) ≤ 0 for every top family A, i.e. the largest fibres have average size ≤ k/2.
- If λ certifies Conjecture 12.5 for 𝒞, then Σ_{Z∈A} (2λ(Z) − 1) ≤ 0 for every top family A, where
  λ(Z) = Σ_{i∈Z} λ_i.

**Corollary 13.6 (unconditional tropical Frankl at the golden ratio).**
- Let c₀ = (3 − √5)/2. The union-closed theorem of Gilmer, as sharpened by Alweiss–Huang–Sellke,
  Chase–Lovett and Sawin, gives, in lattice form, some u ∈ J with |↑u| ≤ (1 − c₀)n. Such a u may be
  taken in M, because u ≤ m implies ↑m ⊆ ↑u.
- Hence every top family A(u), u ∈ K(𝒞), has a point lying in at most (√5 − 1)/2 ≈ 0.618 of its
  members.
- *Proof.* Pick the point i_t for P^t. Some i occurs for infinitely many t; divide by e^{tq·u*}.
- A(u) is neither union- nor intersection-closed in general, so this is not a special case of the theorem
  it comes from.

### 13.4 Amplification: finite certificates for infinite families of counterexamples  [proof]

**Theorem 13.7.** Let P = Π_j N_j^{p_j} with N_j ∈ R(𝒞) and integers p_j ≥ 0. Let v₁ > v₂ > ⋯ be the
distinct values of P, and put s_i(v) = Σ_{Z : P(Z) = v} σ_i(Z). Suppose that for every i the first
non-zero s_i(v) is positive. Then for every large t the lattice Π_j L_j^{×p_j t} is a counterexample to
Frankl. It has |J| = k + t·Σ_j p_j|J₀(L_j)| join-irreducibles, so the counterexamples are of unbounded
size.

In particular: **if one non-atomistic lattice has a top family in which every point lies in more than
half of the members, Frankl's conjecture is false.**

*Proof.* ex_i(Π L_j^{×p_j t}) = Σ_v s_i(v)·v^t by Theorem 13.2 and Prop. 13.1(5). For large t its sign
is the sign of the first non-zero s_i(v). ∎

**(TF), the tropical form of Frankl.** For every P as above, some i has its first non-zero s_i(v)
negative, or all s_i(v) zero. By Theorem 13.7, Frankl implies (TF). (TF) does not obviously imply Frankl:
it sees only the leading level of each fibre power, while a counterexample at t = 1 may be carried by
the lower fibres. So the counterexample question splits:
- **Tropical counterexamples** violate (TF). A *finite* lattice certifies them, and Theorem 13.7 turns
  it into an infinite family. Exhaustive verification cannot exclude these, because the family has
  unbounded |J|. They are a new, finite target for searches (§13.6).
- **Sub-tropical counterexamples** satisfy (TF). Each is "unstable under fibre powers": it is no longer
  a counterexample once its leading fibres dominate. Under Conjecture H1 below, every counterexample is
  of this kind.

(TF) holds automatically over every closure on which Frankl is proved: k ≤ 6 (Theorem 2.14), the
uniform closures of §§10–12, and the punctured stars. This is because fibre powers have the same closure.

### 13.5 Top-fibre avoidance  [proof in two classes + conjecture]

**Conjecture H1 (top-fibre avoidance) — FALSE, Theorem 13.21 (n = 7,721).** In every finite non-atomistic lattice, some maximal
join-irreducible lies above no element of a largest fibre. Equivalently, ⋃A(L) ≠ [k]. In the stronger
form H1″, such an m_l can be chosen with J₀ ∩ ↓m_l ≠ ∅.

H1, applied to the lattices Π L_j^{×p_j} (which are lattices), gives (TF) with the strongest possible
constant: some point lies in **no** top member, against the 0.618 of Corollary 13.6. H1 is a
statement about maxima only. It does not imply Frankl, but it rules out tropical counterexamples
completely.

**Proposition 13.8 (H1″ holds in two classes).**
1. *One non-maximal join-irreducible.* If J₀ = {j}, then:
   - N(Z) = 1 + [Z ∈ G_j and j ≰ m_Z], with G_j the residual closed family of Lemma 10.1;
   - the top family is A = G_j ∖ U_j, where U_j = {Z : j ≤ m_Z} is an up-set;
   - A is ∩-closed and contains ∅, and no member contains any l with j ≤ m_l.
2. *Distributive lattices.* If L = O(Q) is distributive and non-atomistic, then:
   - N(Z) ≤ N(∅) for every Z;
   - N(Z) < N(∅) whenever Z contains some l with J₀ ∩ ↓m_l ≠ ∅.

*Proof.*
1. By Prop. 13.1(4), x = m_{B(x)} ∨ γ(x) with γ(x) ∈ {⊥, j}. So F_Z ⊆ {m_Z, m_Z ∨ j}. The element
   m_Z ∨ j lies in F_Z iff φ_j(Z) = Z, and it differs from m_Z iff j ≰ m_Z.
   - A is ∩-closed: if Z₁, Z₂ ∈ A and Z₁ ∩ Z₂ ∈ U_j, then Z₁ ∈ U_j, since U_j is an up-set.
   - If l ∈ Z and j ≤ m_l, then j ≤ m_Z.
2. Elements of L are down-sets D of Q, and M is the set of maximal elements of Q. The map D ↦ D ∖ Z
   sends F_Z injectively into F_∅. If l ∈ Z and j < m_l with j ∈ J₀, then every image contains j, so
   ∅ is missed. ∎

**Proposition 13.9 (top families under (★)).** Suppose the Max-J closure satisfies (★) of §10.1, and the
top family A of a non-atomistic L contains a positive C (w(C) > 0). Then:
- ∅ ∈ A, and every element of F_∅ ∖ {⊥} is a residual serving every positive member of A;
- in particular, every l with J₀ ∩ ↓m_l ≠ ∅ lies in no positive member of A;
- if every point lies in more than half of the members of A (a (TF) violation), then A has more than
  1 + |A₊| non-empty non-positive members, where A₊ is its positive part.

*Proof.*
- Under (★), a ↦ ρ(a) maps F_C ∖ {m_C} injectively into F_∅ ∖ {⊥}, onto the residuals serving C (§10.1).
  So N(C) − 1 ≤ #{residuals serving C} ≤ N(∅) − 1 ≤ N_max − 1 = N(C) − 1, and equality holds throughout.
- If j ∈ J₀ serves C, then j ≰ m_C. If moreover j ≤ m_l, then l ∉ C.
- Take such an l; it exists because J₀ ≠ ∅. It lies in no member of {∅} ∪ A₊, so in at most
  |A| − 1 − |A₊| members. In a violation this exceeds |A|/2, so |A| − 1 − |A₊| > 1 + |A₊|. ∎

So, on the uniform closures and on every closure with (★), a tropical counterexample needs top families
dominated by non-positive (small) closed sets. That is the opposite of the collapse picture that drives the
residual LP.

In case (1), (TF) for these lattices is exactly Frankl for the ∩-closed families G_j ∖ U_j. These
are ordinary instances of the conjecture, so the tropical problem is not trivial. H1 says more than (TF)
there: the points below j are missed entirely.

### 13.6 Computation  [computation; evidence only]

**Every lattice with n ≤ 14.** `computations/enum_tropical.cpp` uses the enumerator of
`enum_lattices.cpp`; the counts match OEIS A006966. Results are in `results/tropical_n_le_14.txt`.

| n | lattices | non-atomistic | eventual failure (TF) | fibre-power failure, t ≤ 8 | ∅ not top | max N_max/N(∅) | H1 / H1″ failures | Σ_A w > 0 |
|---|---|---|---|---|---|---|---|---|
| 3–12 | 307,768 | 261,882 | 0 | 0 | 37 | 4/3 | 0 / 0 | 0 |
| 13 | 2,018,305 | 1,753,221 | 0 | 0 | 213 | 3/2 | 0 / 0 | 1 |
| 14 | 16,873,364 | 14,845,468 | 0 | 0 | 1,562 | 3/2 | 0 / 0 | 6 |

- **No tropical counterexample, and H1 holds throughout.** In every non-atomistic lattice with
  n ≤ 14, some point lies in no top member. The best "minimum fraction" is 0, against the proven 0.618.
- **The empty fibre is not always on top.** In 1,812 lattices N(∅) < N_max, with ratio up to 3/2. So no
  inequality N(Z) ≤ N(∅) can hold in general. In 1,755 of these 1,812 lattices the top family is a
  single singleton {i}; |J₀| ≤ 4 throughout.
- **The stronger form H1′ is false.** H1′ would ask that every l with J₀ ∩ ↓m_l ≠ ∅ be missed. It fails
  from n = 11 (18 lattices at n = 12; top family {∅, {l}}). The weaker form H1″ survives.
- **AF-max fails along an explicit infinite family.**
  - At n = 13, k = 5, take the lattice with closure {∅, the singletons, {0,1,2}, [5]}. Its fibres are
    4 over {0,1,2}, 3 over ∅, and 1 elsewhere. Its top family {{0,1,2}} has Σ_A w = +1.
  - So Σ_i ex_i(L^{×t}) = 4^t − 5·3^t − 10, which is positive from t = 6, where n = 4,831.
  - AF-max therefore fails for every L^{×t} with t ≥ 6, while Frankl holds there: points 3 and 4 are
    missed by the top family, and k = 5.
  - This closure admits no uniform-weight certificate, as expected from the non-uniform weights of
    Theorem 2.12.

**Beyond n = 14.** `computations/tropical_climb.py` hill-climbs on closure systems of 8–10 points. It
maximises min_i |↑m_i|/n of the fibre powers L^{×4} and L^{×8}. A value > 1/2 would be a
counterexample.
- Predefined success criterion: any value > 1/2, or an H1 failure.
- Stop criterion: 20 minutes per run.
- Outcome: four runs of 20 minutes (g = 8, 9, 9, 10; about 85,000 restarts) found **nothing**. The
  best values were 0.4723 for t = 4 and 0.2505 for t = 8. All of these came from lattices with |J₀| = 1,
  where Proposition 13.8(1) already settles H1″. So this is weak evidence: random closure systems
  rarely produce large J₀. A search that builds J₀ deliberately, residual by residual, is the natural
  next step.

### 13.7 What this means for the programme  [analysis]

1. **The residual LP is tensor-stable, and its limit is 0/1.** Every certificate of §§10–12 is a valid
   linear inequality on R(𝒞), so Theorem 13.3 applies to it. Conversely, a closure-determined certificate
   λ (Conjecture 12.5) can exist only if Σ_{Z∈A}(2λ(Z) − 1) ≤ 0 for every realisable top family A.
   This is the **finite break-out test** asked for: a family of realisable top families with
   min_λ max_A avg_A λ > 1/2 proves that no closure-determined weights exist for 𝒞. Then the residual
   LP, however strengthened, cannot settle 𝒞, and only a proof that uses more than linear fibre
   inequalities can.
   - The certificate for "uniform weights are impossible" is a single lattice with Σ_A w > 0, as found
     at n = 13.
   - For the open uniform closures (U₉,₁₃, U₁₀,₁₄, U₁₀,₁₇) the analogous question is purely about top
     families, i.e. 0/1 data. These closures satisfy (★), so Proposition 13.9 applies: all positive top
     members are served by the whole of F_∅ ∖ {⊥}. That is far more rigid than the LP rays.
2. **Ghost rays.** An LP ray whose fibre vector is 0/1 (supported on a family A in which every point lies
   in more than half the members) is either realised as a top family, and then Frankl is false by
   Theorem 13.7, or it must be killed by a valid inequality. That dichotomy is exactly "proof or
   counterexample", now posed on finite 0/1 objects.
3. **The real target.** Frankl = (TF) + "no sub-tropical counterexample". (TF) is supported by H1,
   which holds for all 19 million lattices with n ≤ 14 and is proved for two classes. The remaining
   difficulty is the sub-tropical part. There, Frankl failure would have to be carried by fibres below
   the top level and disappear under fibre powers. This is where the closure-by-closure work of §§10–12
   was in fact operating, without naming it.

**Open questions.**
- (Q1) Prove H1. §13.8 reduces it, by deleting maximal elements of J₀, to the stronger V3m. It proves
  V3m whenever a dominant element exists at each stage (Corollary 13.13: the sets T_v form a chain).
  The open case is a cycle of maximal elements of J₀ with no dominant one. §13.9 proves that no cycle
  occurs while |J₀| ≤ 3 (Theorem 13.18). The tempting two-element reduction K2 holds for n ≤ 14 but is
  false (§13.10). Finally, H1 itself is false (Theorem 13.21, a projective-plane lattice with n = 7,721), so
  Q1 is answered in the negative; the tropical question is (TF) itself.
- (Q2) Does (TF) imply Frankl? Equivalently, can every counterexample be amplified to a tropical one?
  A positive answer would make Frankl a statement about maxima of fibre vectors.
- (Q3) Describe K(𝒞), the cone of log-fibre vectors. Its normal fan decides which families can be top
  families. Theorem 13.2(3) suggests computing it residual by residual, since products intersect the
  closed families G_b.

### 13.8 Deletion of a non-maximal join-irreducible, and the induction for H1  [proof + computation + conjecture]

**Lemma 13.10 (deletion).** Let u ∈ J₀, and let L₋ᵤ be the join-subsemilattice of L generated by J ∖ {u}
together with ⊥. For x ∈ L put x⁻ = ⋁((J ∖ {u}) ∩ ↓x). Then:
1. L₋ᵤ is a lattice. Its join-irreducibles are J ∖ {u}, its maximal join-irreducibles are the same
   m₁, …, m_k, and B and the Max-J closure are unchanged.
2. N(Z) = N₋ᵤ(Z) + π_u(Z), where π_u(Z) = #{x ∈ F_Z : x⁻ ≠ x}. The map x ↦ x⁻ is injective on the
   elements counted, so 0 ≤ π_u(Z) ≤ N₋ᵤ(Z): adding u at most doubles a fibre.
3. π_u(Z) = 0 whenever u ≤ m_Z, in particular whenever Z ∩ T_u ≠ ∅, where T_u = {l : u ≤ m_l}.
4. π_u(∅) ≥ 1.

*Proof.*
1. L₋ᵤ is a join-subsemilattice with ⊥ of a finite lattice, so it is a lattice. Its joins are those of
   L. Every element is a join of members of J ∖ {u}. An element j ∈ J ∖ {u} is join-irreducible
   there, because the elements of L₋ᵤ strictly below it lie below its lower cover in L. The m_i all
   lie in L₋ᵤ, and the order is induced. So M, B and cl(S) = B(m_S) are unchanged.
2. L₋ᵤ = {x : x⁻ = x}. If x⁻ ≠ x, then x = x⁻ ∨ u, and B(x⁻) = B(x) because every m_i lies in J ∖ {u}.
   So x ↦ x⁻ maps the deleted elements of F_Z injectively (x = x⁻ ∨ u) into the kept ones.
3. If u ≤ m_Z, then for x ∈ F_Z we have x⁻ ≥ m_Z ≥ u, so x⁻ = x⁻ ∨ u = x.
4. u itself is deleted, and B(u) = ∅. ∎

**Corollary 13.11 (telescoping).** Delete the elements of J₀ one at a time, in any order u₁, …, u_q.
Then

  N(Z) = 1 + Σ_s π⁽ˢ⁾(Z),

where the s-th term is zero unless u_s ≰ m_Z. So N(Z) ≤ 2^{|J₀ ∖ ↓m_Z|}, and N(∅) ≥ 1 + |J₀|. Every
fibre vector is reached from the all-ones vector by a chain of such steps.

**Conjecture V3m — FALSE, Theorem 13.21.** In every non-atomistic lattice, some u that is maximal in J₀ has every l with
u ≤ m_l missed by the top family: T_u ∩ ⋃A(L) = ∅. V3m implies H1″, since T_u ≠ ∅.

Variants tested on **all lattices with n ≤ 14** (`enum_tropical.cpp`):

| variant | failures n = 11, 12, 13, 14 |
|---|---|
| for every u ∈ J₀ some l ∈ T_u is missed | 1, 4, 34, 235 |
| for every atom u ∈ J₀ some l ∈ T_u is missed | 1, 4, 34, 235 |
| some atom u ∈ J₀ has T_u missed | 1, 5, 47, 372 |
| **some u ∈ J₀ has T_u missed (V3)** | **0, 0, 0, 0** |
| **some u ∈ Max(J₀) has T_u missed (V3m)** | **0, 0, 0, 0** |

So the witness u has to be taken at the top of J₀, not at the bottom. The 108 dumped failure lattices
were rechecked by an independent Python recomputation. It confirms each failure tag, and that V3m
holds in each.

**Beyond n = 14.** `computations/h1_search.py` builds lattices with many non-maximal join-irreducibles
on purpose: a poset of k top and q low points, plus random Horn rules that model collapse. Join-irreducibles
and fibres are computed from the resulting closure family.
- Runs: (k, q) = (4, 6), (5, 6), (6, 6), (5, 7); 20 minutes each; |J₀| ≥ 3 enforced; 712,350 lattices
  with |J₀| between 3 and 7 and n up to a few hundred.
- Predefined success criterion: V3m score = 1, an H1″ failure, or a (TF) violation. **None occurred.**
- The best V3m score stayed at 0.5, against 1 for a failure. In every lattice met, some maximal u ∈ J₀
  has all of T_u at most half-way up the fibre scale.

**Proposition 13.12 (the induction step).** Let U = Max(J₀) with |J₀| ≥ 2, and suppose some u ∈ J₀ is
*dominant*: T_v ⊆ T_u for every v ∈ U ∖ {u}. If V3m holds for L₋ᵤ, it holds for L.

*Proof.*
- Suppose V3m fails for L, so every T_v (v ∈ U) meets H = ⋃A(L).
- Then T_u meets H: for u ∈ U this is the assumption, and for u ∉ U, T_u contains some T_v.
- Take Z ∈ A meeting T_u. By Lemma 13.10(3), N₋ᵤ(Z) = N(Z) = N_max ≥ N₋ᵤ. So
  A(L₋ᵤ) = A_u := {Z ∈ A : π_u(Z) = 0}, which contains every Z ∈ A meeting T_u.
- V3m for L₋ᵤ gives v maximal in J₀ ∖ {u} with T_v ∩ ⋃A_u = ∅.
- If v < u, then T_v ⊇ T_u, and some member of A_u meets T_u. Contradiction.
- Otherwise v ∈ U ∖ {u}, and some Z ∈ A meets T_v ⊆ T_u. That Z lies in A_u, contradiction again. ∎

**Corollary 13.13.** V3m, and so H1″, holds for every non-atomistic lattice in which the sets
T_v = {l : v ≤ m_l}, v ∈ J₀, form a chain under inclusion. Examples: all of J₀ lies under one m_l, or
the T_v are nested.

*Proof.* Induction on |J₀|. For |J₀| = 1 this is Proposition 13.8(1). Otherwise take u ∈ Max(J₀) with
the largest T_u; it is dominant. L₋ᵤ again has the chain property (same order, fewer elements), and
Proposition 13.12 applies. ∎

Without a dominant element, the same argument gives a map f: U → U with f(u) ≠ u such that every top
member meeting T_{f(u)} has π_u > 0, and so misses T_u. Following f leads to a cycle u₁ → u₂ → ⋯ → u₁ of
maximal elements of J₀. In it, the top members through T_{u_{i+1}} all avoid T_{u_i} and all lose
elements when u_i is deleted. Closing this cycle is the remaining gap in the proof of H1.

### 13.9 Cores of top members, and the cycle for |J₀| ≤ 3  [proof + computation + conjecture]

This section attacks the cycle of §13.8 head-on. It gives a structural lemma about top members (the core
lemma), a "common base" criterion for two top members, and a proof that the cycle cannot occur when
|J₀| ≤ 3. The proofs are short. The general cycle is reduced to a two-element conjecture (K2) that holds
for all lattices with n ≤ 14.

**Notation.** D_Z = J₀ ∩ ↓m_Z for a closed set Z. γ(x) = ⋁(J₀ ∩ ↓x) as in Prop. 13.1, so
x = m_{B(x)} ∨ γ(x). For closed sets V ⊆ Z, the *pull-back* p_V : F_Z → L is x ↦ m_V ∨ γ(x).

**Lemma 13.14 (pull-back).** Let V ⊆ Z be closed and x ∈ F_Z. Then:
1. m_Z ∨ p_V(x) = x, so p_V is injective on F_Z;
2. V ⊆ B(p_V(x)) ⊆ Z;
3. γ(p_V(x)) = γ(x).

*Proof.*
1. m_V ≤ m_Z, so m_Z ∨ p_V(x) = m_Z ∨ γ(x) = x.
2. p_V(x) ≥ m_V and B(m_V) = V because V is closed. Also p_V(x) ≤ x, since m_V ≤ m_Z ≤ x and γ(x) ≤ x.
   So B(p_V(x)) ⊆ B(x) = Z.
3. γ(x) ≤ p_V(x) ≤ x, and γ is monotone and idempotent on these elements. So
   γ(x) ≤ γ(p_V(x)) ≤ γ(x). ∎

**The core.** For a closed Z, put Φ_Z(V) = cl(⋃_{x ∈ F_Z} B(p_V(x))) for closed V ⊆ Z. By Lemma 13.14(2),
Φ_Z(V) is a closed set with V ⊆ Φ_Z(V) ⊆ Z, and Φ_Z is monotone. So the sequence ∅, Φ_Z(∅), Φ_Z(Φ_Z(∅)), …
increases and stops at a closed set core(Z) ⊆ Z. At the fixed point, V ⊆ B(p_V(x)) ⊆ Φ_Z(V) = V. So
p_{core(Z)} maps F_Z injectively into F_{core(Z)}.

**Theorem 13.15 (core lemma).** Let Z be a top member (N(Z) = N_max) and Y = core(Z). Then:
1. p_Y is a bijection F_Z → F_Y. So Y is a top member, Y ⊆ Z, and γ(F_Y) = γ(F_Z);
2. D_Z ⊆ D_Y: every element of J₀ below m_Z is already below m_Y.

*Proof.*
1. p_Y is injective into F_Y, and N(Y) ≤ N_max = N(Z). Lemma 13.14(3) gives the γ-values.
2. Let u ∈ D_Z. Every x ∈ F_Z lies above m_Z ≥ u, so u ≤ γ(x) ≤ p_Y(x). Now m_Y ∈ F_Y, because Y is
   closed. By (1), m_Y = p_Y(x) for some x, so u ≤ m_Y. ∎

**Corollary 13.16 (top members need collapse).**
1. If Z is a top member and D_Z ≠ ∅, then some x ∈ F_Z has B(γ(x)) ≠ ∅. In words, a join of elements of
   J₀ inside the fibre already lies above some m_l.
2. If no join of elements of J₀ lies above any m_l, then every top member avoids every l with
   J₀ ∩ ↓m_l ≠ ∅. So H1′, and hence H1″, holds. Distributive lattices are the basic example: a down-set
   of non-maximal points contains no maximal point. This recovers the tropical content of
   Prop. 13.8(2).

*Proof.*
1. If every B(γ(x)) is empty, then Φ_Z(∅) = ∅, so core(Z) = ∅ and m_Y = ⊥. Theorem 13.15(2) then forces
   D_Z = ∅.
2. Apply part (1) to a top member Z that meets some such l. Then D_Z ⊇ J₀ ∩ ↓m_l ≠ ∅, so a collapse
   would be needed. ∎

**Lemma 13.17 (common base).** Let Z, Z' be top members, and let V ⊆ Z ∩ Z' be closed with
p_V(F_Z) ⊆ F_V and p_V(F_{Z'}) ⊆ F_V. Then γ(F_Z) = γ(F_{Z'}), and so D_Z = D_{Z'}.

*Proof.*
- Both pull-backs are injective (Lemma 13.14(1)). Each has N_max elements and lands in F_V, which has at
  most N_max elements. So both are onto F_V, and by Lemma 13.14(3), γ(F_Z) = γ(F_V) = γ(F_{Z'}).
- The least element of γ(F_Z) is γ(m_Z) = ⋁D_Z, because γ is monotone and m_Z is the least element of
  F_Z. Also D_Z = J₀ ∩ ↓γ(m_Z).
- So D_Z = D_{Z'}. ∎

**Conjecture K2 (at most one hit) — FALSE, §13.10 (n = 37).** In every non-atomistic lattice, at most one u ∈ Max(J₀) has T_u
meeting ⋃A.

**Conjecture W2 (stronger) — FALSE, §13.10.** At most one u ∈ Max(J₀) admits a closed Z ≠ [k] with u ≤ m_Z and
N(Z) ≥ N(∅).

W2 implies K2, because N_max ≥ N(∅), Z ∩ T_u ≠ ∅ implies u ≤ m_Z, and N([k]) = 1 < N(∅).

K2 implies V3m, and so H1″. The proof is by induction on |J₀|:
- If |Max(J₀)| ≥ 2, K2 leaves some u with T_u missed.
- If Max(J₀) = {u}, then u is dominant, and Prop. 13.12 applies.
- The base |J₀| = 1 is Prop. 13.8(1).

In particular, in the cycle of §13.8, K2 says that the top family can reach only one T_{u_i}.

**Theorem 13.18 (K2 and V3m for |J₀| ≤ 3).** K2 holds for every non-atomistic lattice with |J₀| ≤ 3. So
V3m and H1″ hold for all of them.

*Proof.* Write U = Max(J₀) and q = |J₀|. By Cor. 13.11, a closed Z with u ≤ m_Z has
N(Z) ≤ 2^{|J₀ ∖ ↓m_Z|}. Also N_max ≥ N(∅) ≥ 1 + q.

*Small cases.*
- If q ≤ 2, every u ∈ U and every Z with u ≤ m_Z give N(Z) ≤ 2^{q−1} < 1 + q. So no T_u is hit.
- If q = 3 and u ∈ U is not an atom, some v < u lies in J₀. Then u ≤ m_Z gives N(Z) ≤ 2 < 4, so T_u is
  missed.

*The remaining case.* Two distinct a, b ∈ U are both hit and both are atoms. The third element c of J₀
is an atom as well: a join-irreducible strictly below c would lie in J₀ ∖ {c} = {a, b}, and a, b are
maximal in J₀. So J₀ = {a, b, c} is an antichain of atoms, the cycle configuration of §13.8.

*Setting up.*
- Let Z_a ∈ A meet T_a, so a ≤ m_{Z_a}. Every x ∈ F_{Z_a} equals m_{Z_a} ∨ γ(x), and γ(x) is a join of
  atoms containing a. So F_{Z_a} ⊆ {m_{Z_a} ∨ ⋁S : S ⊆ {b, c}}, and 4 ≥ N(Z_a) = N_max ≥ N(∅) ≥ 4.
- Hence N_max = N(∅) = 4, and the four elements m_{Z_a} ∨ ⋁S are distinct members of F_{Z_a}. In
  particular b, c ≰ m_{Z_a}, so Z_a does not also meet T_b.
- The same holds for some Z_b ∈ A meeting T_b, with a, c ≰ m_{Z_b}.

*The common base.*
- F_∅ = {⊥, a, b, c}. So s = a ∨ b ∨ c ∉ F_∅, and V = B(s) is a non-empty closed set.
- s ≤ m_{Z_a} ∨ b ∨ c ∈ F_{Z_a}, so V ⊆ Z_a. Likewise V ⊆ Z_b.
- For x ∈ F_{Z_a} ∪ F_{Z_b}, both m_V and γ(x) lie below s. So V ⊆ B(p_V(x)) ⊆ B(s) = V, and V is a
  common base.

*Conclusion.* Lemma 13.17 gives D_{Z_a} = D_{Z_b}. So a ≤ m_{Z_b}, a contradiction. ∎

**Corollary 13.19.** V3m and H1″ hold for every non-atomistic lattice in which the following process
reaches |J₀| ≤ 3: delete a dominant maximal element of J₀ (Prop. 13.12), as long as one exists. This
contains Cor. 13.13 and every lattice with |J₀| ≤ 3.

*Proof.* Theorem 13.18 at the end of the process, then Prop. 13.12 back up the chain. ∎

**How the proof of Theorem 13.18 generalises, and where it stops.**
- The argument has two steps:
  1. two hit atoms force a *common base* for their top members;
  2. a common base forces equal D's (Lemma 13.17).
- Step 2 is general.
- Step 1 used the full cube F_{Z_a} = {m_{Z_a} ∨ ⋁S}, available only because N_max ≤ 2^{q−1} = 1 + q at
  q = 3.
- In general, the natural candidate is the joint iteration V ← cl(⋃_{x ∈ F_Z ∪ F_{Z'}} B(p_V(x))) from
  V = ∅. If it stays inside Z ∩ Z', its limit is a common base.
- So, by Lemma 13.17, for two top members with different D's the joint iteration always leaves
  Z ∩ Z'. This part is proved.
- What is missing in general is the converse pressure: an argument that two hit elements a ≠ b of
  Max(J₀) keep the joint iteration inside Z_a ∩ Z_b.
- There is also the case of one top member Z with two elements of Max(J₀) below m_Z. At q = 3 it was
  excluded by counting alone. W2 excludes it in general.

**Strengthenings tested and refuted.** Each of these would have made the induction of §13.8 go through.
- **P1:** N(Z) ≤ |F_∅ ∩ ↑u| for every Z with u ≤ m_Z. It would imply V3m.
  - For all u ∈ Max(J₀), it is false from n = 7.
  - For some u ∈ Max(J₀), it fails 2, 13 and 119 times at n = 11, 12, 13.
- **Π:** 2π_v(Z) ≤ π_v(∅) for the deletion counts of Lemma 13.10. It would make S inherit through deletions.
  It is false. Even the weakest form, asking it for some maximal v, fails in 86,589 lattices at n = 13,
  with ratio up to 3.
- **Canonical witness rules for S:**
  - every u with the smallest T_u, or some such u;
  - every u of largest height;
  - every u.

  All are false at n = 13. The failure counts are 14,554, 4,482, 19,413 and 24,015, among 1,364,514
  lattices with |Max(J₀)| ≥ 2.
- These are measured with `enum_tropical.cpp` compiled with `-DEXTRA`.

**Computation** (`enum_tropical.cpp`, all lattices with n ≤ 14; `core_check.py`, an independent Python
check on random lattices).

| statement | n ≤ 13 | n = 14 |
|---|---|---|
| core lemma: p_Y(F_Z) ⊆ F_Y and D_Z ⊆ D_Y, for every top member (checked / with core ≠ Z) | 2,053,925 / 36,147, no violation | 15,027,998 / 166,018, no violation |
| K2: lattices with ≥ 2 hit u ∈ Max(J₀) | 0 | 0 |
| W2: lattices with ≥ 2 such u | 0 | 0 |
| S of the previous round: some u ∈ Max(J₀) has 2N(Z) ≤ N(∅) for all Z ≠ [k] with u ≤ m_Z | holds, worst ratio 1/2 | **fails once** (N(∅) = 3, N(Z) = 2) |
| lattices where ≥ 2 elements u ∈ Max(J₀) fail the S condition | 20 (n = 12, 13) | 218 (up to 3 failing u) |
| pair bound M_a + M_b ≤ N(∅), with M_u = max{N(Z) : Z ≠ [k], u ≤ m_Z} | fails from n = 11 (ratio up to 3/2) | fails 1,436 times (ratio up to 8/5) |

- `core_check.py` checked the core lemma, K2 and Int (below) on 39,666 random lattices with |J₀| ≥ 3. It
  found no violation. These are closure families from `h1_search.py` with k = 4 and q = 5, seeds 11 and 12
  (the second in antichain mode), 30 s each.
- **Search in the cycle regime.** `h1_search.py` has a new antichain mode: low points are atoms, and
  collapse rules send pairs or triples of atoms, or (top, atom) pairs, onto top points. Four 20-minute runs
  were made, with (k, q) = (4,6), (5,6), (5,7), (6,6), seeds 1–4, and 769,350 designs evaluated.
  - Predefined success criterion: V3m score 1, an H1″ failure, or a (TF) violation. **None occurred.**
  - The best H1″ and V3m scores were again 1/2.
- The n = 14 lattice that refutes S is the following. M = {m₀, m₁, m₂}, where m₀ is an atom; J₀ = {a, b},
  two atoms with T_a = {1} and T_b = {2}; a ∨ b collapses onto m₀. Its fibres are 4 over {0}, 3 over ∅,
  2 over {0,1} and {0,2}, and 1 elsewhere. Both T's are missed, as V3m and K2 require. Only the factor 2 in
  S fails.

**Two more regularities of top families**, both found by probing all lattices with n ≤ 14.

**Conjecture Int — FALSE, §13.10 (n = 311).** The top family A is closed under intersection. In particular, it has a least member.
- Int holds for every non-atomistic lattice with n ≤ 14: no failure among 16.9 million lattices at
  n = 14. `core_check.py` confirms it on its random lattices.
- Int is not explained by an FKG-type inequality. Log-supermodularity N(Z ∩ Z′) N(cl(Z ∪ Z′)) ≥ N(Z) N(Z′)
  fails from n = 8 (643 lattices at n = 11, 373,045 at n = 14).
- Even the tropical form max(N(Z ∩ Z′), N(cl(Z ∪ Z′))) ≥ min(N(Z), N(Z′)) fails, 54 times at n = 14. So Int
  is a statement about maxima only.

**Conjecture Ustab — FALSE, §13.10.** At most one top member Y has core(Y) = Y and D_Y ≠ ∅.
- No failure for n ≤ 14.
- With Int, the least top member Z₀ always has core(Z₀) = Z₀, since its core is a top member inside it.

**Reduction.** K2′ says that at most one u ∈ Max(J₀) lies below m_Z for some top member Z. K2′ implies K2,
and it follows from Ustab together with the following conjecture.

**Conjecture Single — FALSE, §13.10.** A top member Y with core(Y) = Y has at most one element of Max(J₀) below m_Y.

*Proof of the reduction.* Let u ≤ m_Z with Z a top member. Iterating cores (Theorem 13.15) gives a top
member Y ⊆ Z with core(Y) = Y and u ≤ m_Y. By Ustab this Y is the same for every such u. By Single there
is at most one such u. ∎

- Single is implied by W2, so it holds for n ≤ 14.
- Deletion gives part of K2′. Suppose a, b ∈ Max(J₀) both lie below m_Y for one top member Y. Delete a.
  - Y stays a top member of L₋ₐ, because π_a(Y) = 0 and N₋ₐ ≤ N.
  - Every element of J₀ below a that becomes maximal in J₀ ∖ {a} lies below m_Y, next to b. That
    contradicts K2′ for L₋ₐ.
- So in a counterexample to K2′ with the fewest elements of J₀ (a minimal one), the following holds when
  a, b lie below one m_Y: every element of J₀ below a is also below some other element of Max(J₀), and
  the same for b.

**Status of the cycle.**
- [proof] There is no cycle while |J₀| ≤ 3, or more generally whenever the dominant deletions reach
  |J₀| ≤ 3.
- [proof] Top members carry their D's down to their cores.
- [proof] Top members with different D's have no common base.
- [false, §13.10] K2 and the stronger W2. Both hold on all 19.2 million lattices with n ≤ 14, but an
  explicit lattice with n = 37 refutes them.
- [false, §13.10] Int (top families are ∩-closed), Ustab and Single. These also hold for n ≤ 14 and fail
  for explicit gadget lattices with n = 311 and n = 1681.
- The cycle therefore stays open in the form V3m / H1″ itself. See §13.10 for what survives.
- [false] Quantitative strengthenings: S, the pair bound, P1, Π, and the canonical witness rules. These
  are recorded as false, not patched.

### 13.10 Collapse gadgets: the n ≤ 14 regularities are small-n artefacts  [computation + proof]

The conjectures K2, W2, Int, Ustab and Single of §13.9 hold for all 19.2 million lattices with n ≤ 14.
They are all false. The counterexamples are explicit "collapse gadgets" with |J₀| ≥ 5, which is out of
reach of the enumeration: at n ≤ 14 we saw |J₀| ≤ 4 in the relevant cases. This is a warning about the
exhaustive evidence for every statement in §13 that involves large J₀, including V3m and H1″ themselves.

Each gadget is a closure system on hubs (future elements of M) and atoms (future elements of J₀):
- each hub lies above a set of atoms;
- Horn rules {x, y} → h say that the join of the atoms x, y lies above m_h.

`computations/gadget_lattices.py` enumerates the closed sets with Ganter's next-closure algorithm. It
computes everything from the closure operator (program 1). It then recomputes J, Max J, J₀ and all fibres
from the bare family of closed sets with `h1_search.analyse` (program 2, `--check`). The two agree on
every gadget below. The next-closure enumeration also agrees with brute-force enumeration of all subsets
on the gadgets small enough for it.

**Gadget K2(r) (refutes K2, W2 and Single).**
- *Structure.*
  - One hub z₀ above two atoms a, b.
  - Atoms c₁, …, c_r, each below a private hub z_i.
  - Rules: c_i c_j → z₀, a c_i → z₀ and b c_i → z₀.
- *Fibres.* Then N({z₀}) = 2^r: the elements m₀ ∨ ⋁S, S ⊆ {c_i}, where every collapse is absorbed by z₀.
  But F_∅ = {⊥, a, b, a ∨ b, c₁, …, c_r}, so N(∅) = r + 3.
- *r = 3:* n = 37, N_max = 8 > N(∅) = 7, top family {{z₀}}. Both a and b are maximal in J₀, and
  T_a = T_b = {z₀} is hit. So K2 (and W2, Single) fail. V3m and H1″ hold via the c_i.
- *r = 4:* n = 93, fibres 16 against 8.

**Gadget tied² (refutes Ustab and the "two classes" pattern).**
- *Structure.* Take K2(3) without the rule c₁ c₂ → z₀. Then N({z₀}) = N(∅) = 8, the top family is
  {∅, {z₀}}, and there are two classes (n = 41).
- *Product.* Its direct square (n = 1681) has top family {∅, {z₀}, {z₀′}, {z₀, z₀′}}. That is four classes,
  three of them with J₀ below m. Top families of direct products are products of top families, so the
  number of classes is unbounded.

**Gadget Paley (refutes Int).**
- *Structure.*
  - Hubs z (above a, b) and w (above c, d).
  - Nine atoms e_{ij} on a 3 × 3 grid, each below a private hub.
- *Rules.*
  - Grid pairs in a common row or column → w, all other grid pairs → z.
  - a e, b e → z and c e, d e → w.
  - a c → every private hub. This rule stops m_z ∨ m_w from carrying a large fibre.
- *Why the tie.* The row/column graph (Paley 9, i.e. K₃ □ K₃) is self-complementary and has 34
  independent sets. So N({z}) = N({w}) = 35, while N(∅) = 12 + 9 = 21.
- *Result.* The lattice has n = 311, k = 11 and |J₀| = 13. Its top family is {{z}, {w}}, but {z} ∩ {w} = ∅
  is not top. So Int fails, and two core-stable top members have J₀ below them, so Ustab fails too. V3m,
  H1″ and H1 hold: the private hubs are missed.

**What survives from §13.9.**
- [proof] The core lemma (13.15), the collapse corollary (13.16), the common-base lemma (13.17) and
  Theorem 13.18 with Corollary 13.19 (no cycle for |J₀| ≤ 3).
- [proof] Int *within a class* (Lemma 13.20 below).
- [conjecture] V3m, H1″ and H1. Their n ≤ 14 evidence has the same weakness as K2's. The hub model below
  is the targeted test.

**Lemma 13.20 (one class is ∩-closed).** Write 𝒮_Z = {J₀ ∩ ↓x : x ∈ F_Z} for the family of J₀-parts of
a fibre.
1. For any closed Z, Z′: 𝒮_Z ∩ 𝒮_{Z′} ⊆ 𝒮_{Z∩Z′}, so N(Z ∩ Z′) ≥ |𝒮_Z ∩ 𝒮_{Z′}|.
2. If Z, Z′ are top members with 𝒮_Z = 𝒮_{Z′}, then Z ∩ Z′ is a top member with the same family.
3. Each class of top members (equal 𝒮) has a least member, which is core(Z) for every member Z of the
   class.

*Proof.*
1. In the closure system on J, the element of L with M-part V and J₀-part S is V ∪ S. If V ∪ S and
   V′ ∪ S are closed, so is their intersection (V ∩ V′) ∪ S.
2. Part (1) and maximality.
3. The least member exists by (2). Call it Z₀. By the core lemma, core(Z) lies in the class and below Z,
   so core(Z) ⊇ Z₀. Conversely Z₀ is a fixed point of Φ_Z, because Z₀ ∪ S is closed for every
   S ∈ 𝒮_Z. So the least fixed point core(Z) ⊆ Z₀. ∎

**The hub model.** This model is the common form of all the gadgets.
- *Data.* Hubs P and atoms Q. Each hub h lies above a non-empty below(h) ⊆ Q, and every atom lies below
  some hub. Each pair of atoms has a target set tgt(x, y) ⊆ P, which is empty for pairs inside one
  below(h).
- *Elements.* The closed sets are the pairs (Z, S) with below(Z) ⊆ S and tgt(S) ⊆ Z, and

    N(Z) = #{S ⊆ Q : below(Z) ⊆ S, tgt(S) ⊆ Z}.

  So N is a sum of indicators of intervals [tgt(S), {h : below(h) ⊆ S}].
- *What H1 means here.* M = P and J₀ = Q, so H1 fails iff the top family covers all hubs. Then H1″ and
  V3m fail as well.
- *Symmetric designs.* If the design is invariant under a group transitive on P, H1 fails iff some
  non-empty Z attains N_max.
- *Collapse onto an endpoint never breaks H1.* Suppose every target lies in its own pair, i.e.
  tgt(x, y) ⊆ {h(x), h(y)}, with private atoms. Then N(Z) ≤ i(F − Z) < i(F) = N(∅) for Z ≠ ∅, where F is
  the graph of firing pairs and i counts independent sets. Third-party targets are what the gadgets
  exploit.
- `computations/hub_search.py` computes N in this model in O(3^q). It agrees with `gadget_lattices.py` on
  K2(3), tied and Paley. It hill-climbs on designs towards a cover of all hubs.

**Searches in the hub model.** The predefined success criterion was a cover of all hubs by the top family
(H1 fails), or a (TF) violation. The stop criterion was the time budget.
- `hub_search.py`, general designs:
  - four runs of 20 minutes, (p, q) = (4,8), (5,10), (6,10), (6,12), seeds 1–4;
  - 12,835,443 designs evaluated;
  - **nothing found**; the best covers were 2/4, 3/5, 4/6 and 3/6 hubs.
- `circulant_hub.cpp`, translation-invariant designs on ℤ_p with private atoms:
  - here H1 fails iff some non-empty Z has N(Z) ≥ N(∅);
  - five-minute runs for p = 13, 15, 17, comparing all Z ∋ 0 with |Z| ≤ 3 against N(∅);
  - the climb always returns to the design with no firing at all, where N({0})/N(∅) = 1/2. No firing
    pattern did better.
- This is evidence, not proof.

**Hub model with two hubs (proof).** With p = 2, the top family is {∅}, so H1 holds.

*Proof.* Write B_i = below(h_i), so Q = B₁ ∪ B₂.
- Pairs inside B₁ never fire, so every S ⊆ B₁ has tgt(S) = ∅. Hence N(∅) ≥ 2^{|B₁|}, plus one more
  (S = B₂) if B₂ ⊄ B₁.
- An element counted by N({h₂}) has S = B₂ ∪ R with R ⊆ B₁ ∖ B₂. So N({h₂}) ≤ 2^{|B₁ ∖ B₂|}.
  - If B₂ ⊆ B₁, this is < 2^{|B₁|}, because B₂ ≠ ∅.
  - Otherwise it is ≤ 2^{|B₁|} < N(∅).
- Symmetrically N({h₁}) < N(∅), and N({h₁, h₂}) = 1 < N(∅). ∎

- The general hub model is now the natural testing ground for H1, since it contains every gadget.

### 13.11 H1, H1″ and V3m are false: projective-plane hub lattices  [proof + computation]

**Theorem 13.21.** Let q be a prime power with q ≥ 5, and p = q² + q + 1. There is a finite lattice L_q
with these properties:
- it has p maximal join-irreducibles m_0, …, m_{p−1};
- it has p non-maximal join-irreducibles, one atom below each m_g;
- every maximal join-irreducible lies in a member of the top family.

So H1, H1″ and V3m all fail. For q = 5 we have n = 7,721, N_max = N(∅) = 32, and the top family is
{∅} ∪ {{g} : g ∈ ℤ₃₁}. For q = 7 we have n = 125,003, N_max = 128 > N(∅) = 58, and the top family is
exactly the 57 singletons.

*Construction.*
- **The plane.** Let B ⊆ ℤ_p be a perfect (p, q+1, 1) difference set with 0 ∈ B. Singer's theorem gives
  one for every prime power q; for q = 5, B = {0, 1, 3, 8, 12, 18} mod 31. The lines L_t = B + t
  (t ∈ ℤ_p) form a projective plane of order q: every pair of points lies on exactly one line. Line L_t
  contains t, and is called the line *absorbed* by t.
- **Ground set.** Hubs g ∈ ℤ_p and atoms x_g (g ∈ ℤ_p).
- **Closed sets.** A set X is closed when:
  1. g ∈ X implies x_g ∈ X;
  2. x_a, x_b ∈ X with a ≠ b implies t ∈ X, where t absorbs the line through a and b. Possibly t ∈ {a, b}.
- L_q is the lattice of closed sets.

*Proof.*
1. **The join-irreducibles.**
   - Every closed set is the join of the closures of its points. So the join-irreducibles are among the
     point closures {x_a} and {g, x_g}.
   - {x_a} is closed (no rule has one premise), and its only lower cover is ∅.
   - The closed subsets of {g, x_g} are ∅ and {x_g}, so {g, x_g} has the unique lower cover {x_g}.
   - Hence J = {x_a} ∪ {m_g}, with m_g = {g, x_g}. The m_g are pairwise incomparable and the x_a are not
     maximal. So M = {m_g} and J₀ = {x_a}, an antichain of atoms with T_{x_g} = {g}.
2. **Fibres.**
   - Write a closed set as Z ∪ x_S, with Z the hubs and S ⊆ ℤ_p the atom indices. Rules 1 and 2 say
     exactly Z ⊆ S and t(S) ⊆ Z, where t(S) is the set of absorbers of lines through two points of S.
   - B(Z ∪ x_S) = Z. Hence N(Z) = #{S : Z ⊆ S, t(S) ⊆ Z}.
3. **N(∅) = p + 1.** Every pair of points lies on a line, so t(S) = ∅ iff |S| ≤ 1.
4. **N({0}) = 2^q.**
   - Let S ∋ 0. For s ∈ S ∖ {0}, the line through 0 and s must be absorbed by 0. That line is B, so s ∈ B.
   - Conversely, if 0 ∈ S ⊆ B, every pair of S lies on B and has absorber 0.
   - So the S counted are exactly {0} ∪ R with R ⊆ B ∖ {0}.
5. **Symmetry.** Translation a ↦ a + 1 maps lines to lines and absorbers to absorbers. So it is an
   automorphism of L_q that permutes the m_g transitively and maps fibres to fibres, and the top family A
   is translation-invariant.
6. **Conclusion.**
   - For q ≥ 5, 2^q ≥ q² + q + 2: equality at q = 5, and the left side at least doubles while the right
     side grows by 2q + 2 ≤ q² + q + 2. So N({0}) ≥ N(∅).
   - Hence A ≠ {∅}: if ∅ were the only top member, N(∅) > N({0}).
   - A non-empty member of A and its translates cover ℤ_p, so ⋃A = [k]. ∎

*Computation (three independent ways).*
- `computations/singer_hub.cpp` enumerates the closed atom sets by next-closure and evaluates N(Z) by the
  formula of step 2. It checks the difference set, the plane, and the translation invariance of A.
- `computations/gadget_lattices.py singer q --check` builds the closure system on hubs and atoms as Horn
  rules. It enumerates the lattice by next-closure, computes J and M from the closure operator, and then
  recomputes everything from the bare family with `h1_search.analyse`.

| q | p | n | N(∅) | N({0}) | N_max | top family | H1 / H1″ / V3m |
|---|---|---|---|---|---|---|---|
| 2 | 7 | 86 | 8 | 4 | 8 | {∅} | hold |
| 3 | 13 | 431 | 14 | 8 | 14 | {∅} | hold |
| 4 | 21 | 1,836 | 22 | 16 | 22 | {∅} | hold |
| 5 | 31 | 7,721 | 32 | 32 | 32 | {∅} ∪ 31 singletons | **fail** |
| 7 | 57 | 125,003 | 58 | 128 | 128 | the 57 singletons | **fail** |

- All programs agree on every entry they computed. The Python check ran for q ≤ 5; for q = 7 only
  `singer_hub.cpp` ran.
- The earlier searches missed this for two reasons. `circulant_hub.cpp` allowed only third-party targets,
  while here a pair on the line absorbed by one of its endpoints collapses onto that endpoint. And
  `hub_search.py` used p ≤ 6 hubs, against p = 31 needed here.

**What this does and does not refute.**
- **Refuted:** H1, H1″ and V3m (Conjectures of §§13.5, 13.8). Hence Q1 is answered in the negative, and the
  deletion induction of §13.8 cannot be completed in general. Prop. 13.8, Cor. 13.13, Thm 13.18 and
  Cor. 13.19 remain theorems for their classes.
- **Not refuted: (TF) and Frankl.**
  - (TF) holds in L_q: each hub lies in 1 of the 32 top members (q = 5), or in 1 of 57 (q = 7).
  - L_q itself satisfies Frankl comfortably: |↑m_g|/n = 667/7,721 ≈ 0.086 for q = 5 and
    7,309/125,003 ≈ 0.058 for q = 7.
  - H1 was only a sufficient condition for (TF). It said that some point lies in *no* top member. The true
    tropical question is quantitative: is some point in at most half of the top members?
- **Consequence for the programme.** The route "H1 ⇒ (TF)" is closed. The open tropical problem is (TF)
  itself, with the unconditional bound 0.618 of Cor. 13.6 still standing. The hub model now serves (TF):
  - a hub design whose top family has every hub in more than half of its members would be a Frankl
    counterexample, by Theorem 13.7;
  - the projective-plane lattices show that top families can be made to cover everything, but so far only
    with small members.

### 13.12 Searching for a (TF) violation  [proof + computation]

**The target.** A failure of H1″ does not refute Frankl: Theorem 13.21 gives one, and its lattices satisfy Frankl
and (TF). What refutes Frankl is a **(TF) violation**: a closure 𝒞 and P = Π N_j^{p_j}, N_j ∈ R(𝒞), such that for every
point i the first non-zero level sum s_i(v) is positive (Theorem 13.7). In particular it suffices that every point
lies in more than half of the top members of one lattice. By Cor. 13.6 some point always lies in at most 0.618 of
them, so the window is (1/2, 0.618]. Since Frankl holds for k ≤ 6 (Theorem 2.14), and fibre powers keep the
closure, a violation needs k ≥ 7.

This section proves two restrictions on where a violation can live, and reports searches in what remains.

**Proposition 13.22 (extreme points).** Let i ∈ [k] with i ∉ cl([k] ∖ {i}). Then Σ_Z σ_i(Z) P(Z) ≤ 0 for every
P ∈ R(𝒞), and for every P the first non-zero s_i(v) is negative, or all are zero. So no lattice over 𝒞, and no
product of such, violates (TF) through the point i. In particular (TF) holds over every closure with an extreme
point: the Boolean closure, every convex geometry, and every hub design in which some hub is fired by no pair of atoms
that both lie below other hubs.

*Proof.*
- P is the fibre vector of a lattice L over 𝒞 (a fibre product, Theorem 13.2). Apply Lemma 2.13 to L with
  C = {i} (closed, Prop. 13.1(2)). Then R = [k] ∖ {i}, and Z = cl(R) = R because i ∉ cl(R). Take Y = R.
- The lemma gives #{a : i ∈ B(a)} ≤ #{b : B(b) ⊆ R}, i.e. Σ_{Z∋i} P(Z) ≤ Σ_{Z∌i} P(Z).
- Apply this to P^t (the t-th fibre power) for every t ≥ 1: Σ_v s_i(v) v^t ≤ 0. For large t the sign of the left
  side is the sign of the first non-zero s_i(v). ∎

In the hub model of §13.10, cl(hubs ∖ {h}) contains h iff some pair of atoms, both below hubs other than h, fires h.
So every hub of a violating design must be fired by such a pair. "Tournament" designs, where every pair fires one of
its own endpoints, have the Boolean closure; they reach Frankl ratios near 1/2 but are excluded by the proposition.

**Proposition 13.23 (large blocks).** Let D = (p, q, below, tgt) be any hub design (atoms may be shared, a pair may
fire several hubs). Let D_r replace every atom by r copies with the same rules (copies of one atom fire nothing). Then
for every r with 2^r − 1 > 2^q, the top family of D_r has a hub that lies in at most half of its members.

*Proof.*
1. **The fibres.** Write w = 2^r − 1. A closed atom set of D_r is determined by its support S ⊆ [q] together with
   the copies chosen. Copies of atoms in below(Z) must all be present, and every other atom of S contributes
   w non-empty choices. The rules see only S. Hence
     N_r(Z) = Σ_{S ∈ 𝒲(Z)} w^{φ(Z,S)},   𝒲(Z) = {S : below(Z) ⊆ S, tgt(S) ⊆ Z},   φ(Z, S) = |S ∖ below(Z)|.
2. **The top family has top degree.** Let φ* = max φ over all witnesses (Z, S); φ* ≥ 1 (Z = ∅, S one atom). If Z has
   a witness with φ = φ*, then N_r(Z) ≥ w^{φ*}. Otherwise N_r(Z) ≤ 2^q w^{φ*−1} < w^{φ*}. So every top member Z has
   a witness S_Z with φ(Z, S_Z) = φ*.
3. **Intersections are witnesses.** If S_i ∈ 𝒲(Z_i), then S₁ ∩ S₂ ∈ 𝒲(Z₁ ∩ Z₂):
   below(Z₁∩Z₂) ⊆ below(Z₁) ∩ below(Z₂) ⊆ S₁ ∩ S₂, and tgt(S₁∩S₂) ⊆ tgt(S₁) ∩ tgt(S₂) ⊆ Z₁ ∩ Z₂.
4. **The exchange inequality.** Write B_i = below(Z_i) and Y_i = S_i ∖ B_i, with |Y_i| = φ*. Then
   φ(Z₁∩Z₂, S₁∩S₂) ≥ |S₁∩S₂| − |B₁∩B₂|. Since |S₁|+|S₂| = |S₁∩S₂| + |S₁∪S₂|, and likewise for B,
     2φ* = (|S₁∩S₂| − |B₁∩B₂|) + |(S₁∪S₂) ∖ (B₁∪B₂)| ≤ φ* + |(Y₁ ∖ B₂) ∪ (Y₂ ∖ B₁)|.
   Hence |Y₁ ∩ B₂| + |Y₂ ∩ B₁| ≤ φ*.
5. **Averaging.** Draw Z₁, Z₂ independently and uniformly from the top family A, with Y_i, B_i from S_{Z_i}. Let μ
   be the law of one draw. Taking expectations in step 4:
     2 Σ_x μ(x ∈ Y) μ(x ∈ B) ≤ φ* = Σ_x μ(x ∈ Y),   i.e.   Σ_x μ(x ∈ Y)(2μ(x ∈ B) − 1) ≤ 0.
   The weights μ(x ∈ Y) sum to φ* > 0. So some atom x with μ(x ∈ Y) > 0 has μ(x ∈ B) ≤ 1/2.
6. Let h be a hub with x ∈ below(h). Then h ∈ Z implies x ∈ below(Z) = B. So h lies in at most half of the
   members of A. ∎

*Remarks.*
- Step 4 is the whole mechanism: two optimal witnesses can "use" each other's free atoms only φ* times in total.
  The same algebra works with weights (atom x blown up to r_x = c_x·r copies), and in any finite lattice for the
  free count φ(x) = |J₀ ∩ ↓x| − |D_{B(x)}| on maximisers of φ.
- So, in the hub model, a violation must come from **small blocks**: a top member must win through the *number*
  of its witnesses, not through the dimension φ of its best witness. With r = 1 one has
  2^{α(Z)} ≤ N(Z) ≤ Σ_{j ≤ α(Z)} C(q, j), with α(Z) = max φ, so the ordering of fibres follows α only up to a factor
  polynomial in q per unit of α. That gap is where a violation would have to live.
- *Check.* `computations/block_tf_check.py` (i) compares the fibre formula of step 1 with `hub_search.fibres` run on
  the explicit blow-up, for r = 1, 2; (ii) asserts the conclusion for r = 40 on random designs.
  `computations/tropical_hub.cpp` searches the r → ∞ limit directly; the proposition says its score never exceeds
  1/2.

**A further necessary condition.** Let A be the top family of P and C ∈ A non-empty. The count form of Cor. 13.4,
with Y = C ∩ cl(C^c) (closed), has left side ≥ 1 (C itself), so A has a member inside C ∩ cl(C^c). So if A is an
antichain other than {∅}, then cl(C^c) = [k] for every C ∈ A: the complement of each top member generates
everything.

**Searches** [computation; evidence only]. Predefined success criterion for every run: an exact Theorem 13.7
violation (all first non-zero level sums positive), or F_t > 1/2, where F_t = min_h Σ_{Z∋h} N^t / Σ N^t is the Frankl
ratio of the fibre power L^{×t}. A hit would then be rechecked by `gadget_lattices.py` (a different program). Stop
criterion: a time budget of 15 minutes per run. Designs with an extreme hub are skipped (Prop. 13.22).

| program | model | designs evaluated | best found | violations |
|---|---|---|---|---|
| `tf_hub.cpp 7 11 … big` | general hub model, 7 hubs, 11 atoms (shared atoms, set-valued rules) | 30,993,791 | a single top member with 5 of 7 hubs | 0 |
| `tf_hub.cpp 8 10 … big` | general hub model, 8 hubs, 10 atoms | 41,576,941 | a single top member with 6 of 8 hubs | 0 |
| `circ_tf.cpp 16 … 2 big` | translation-invariant, private atoms, k = 16, ≤ 2 targets per pair | 1,774,661 | top family always {∅}; best N(Z)/N_max off the top 0.64 | 0 |
| `circ2_tf.cpp 7 2` / `9 2` | translation-invariant, two atom orbits (shared atoms allowed), k = 7, 9 | 4,754,714 / 224,159 | top family always {∅} | 0 |
| `tropical_hub.cpp 13 circ` / `15 circ` / `14 gen` | r → ∞ limit (Prop. 13.23 says score ≤ 1/2) | 12,669,611 / 3,074,328 / 6,805,123 | min frequency 0.154 / 0.200 / 0.001 | 0 |

- Shorter runs with earlier objectives (F_t only, or a flat ratio), on k = 13–16 and on 7–8 hubs, were stopped when
  the objective was improved. None reported a hit.
- **What the searches show.** In translation-invariant designs with fewer than ~20 hubs, the top family is {∅}:
  no non-empty set even ties N(∅). In the private model a counting heuristic (not a proof) explains this.
  - N({h}) counts the sets S ∋ h all of whose pairs fire exactly h, while N(∅) ≥ k + 1. A graph with e edges has
    at most about 2^{√(2e)} cliques, so N({h}) ≥ k + 1 needs about (log₂ k)²/2 pairs firing h.
  - By symmetry every hub needs that many, about k(log₂ k)²/2 pairs in all, against k(k−1)/2 available. That is
    impossible until k is near 20 (compare p = 31 in Theorem 13.21).
  - Without symmetry, the search easily makes one large set the unique top member: let all targets lie in one set T,
    so that N(T) = 2^{q−|B(T)|}. A unique top member other than [k] never violates (TF).
  - The difficulty is to make several large sets tie at the top while they cover every hub more than half the time.
- **Guidance for a construction**, from Props. 13.22–13.23 and the necessary condition above. A violation needs:
  - k ≥ 7;
  - a closure without extreme points;
  - top members whose complements generate everything (when the top family is an antichain);
  - in the hub model, small blocks, where large top members win by the number of their witnesses rather than their
    dimension.

  None of the searched families meets all of these at once. That is consistent with (TF), but it is not evidence
  of much weight, because the sizes reachable by enumeration (≤ 20 atoms) are small. In Theorem 13.21, H1 needed
  p = 31.

### 13.13 Targeted algebraic constructions: translation-invariant designs  [proof + computation]

Following §13.12, this section tries to engineer a violation algebraically rather than by search. Setting:
- a finite abelian group G of hubs, each hub above a private atom;
- pair rules invariant under translation: the pair {a, a+d} fires a + Φ(d), with Φ(−d) = Φ(d) − d (or no rule);
- the intended top family is the orbit of one set T with |T| > |G|/2.

Translation is transitive on the hubs, so every hub lies in the fraction mean_{Z∈A}|Z| / |G| of the top members.
A violation therefore only needs the top family to consist of sets larger than |G|/2. In this setting, write
K_T(d) for the intersection of the translates of T that contain both 0 and d (all of G if there are none).

**Lemma 13.24 (closure compatibility).** If T is closed, then Φ(d) ⊆ K_T(d) for every d. If moreover
K_T(d) = {0, d} for every d, then every rule fires an endpoint of its own pair. Then every set of hubs is closed, and
by Prop. 13.22 (TF) holds at every point, for every lattice with this closure.

*Proof.* The translates of T are closed by invariance. A translate T + j containing 0 and d must contain the targets of
the pair {0, d}. If every rule fires an endpoint, then t(Z) ⊆ Z for every hub set Z, so every point is extreme. ∎

So a translation-invariant violation needs a T with *betweenness*: some translate-intersection K_T(d) must contain a
third point. Pseudorandom sets have none.
- *Computation* (`targeted_T.cpp`): K_T(d) = {0, d} for every d for the Paley sets Q ∪ {0} with p = 31 and 43, and for
  random sets of density 0.55 in ℤ_31.
- *Computation* (`paley_rules_scan.py`): the rule τ(a, b) = (a+b)/2 + c·|a−b| is the most symmetric one. It is
  equivariant under multiplication by the squares, and every Q-equivariant single-target rule has this form. It makes
  Q ∪ {0} or N ∪ {0} closed only for c = ±1/2, the Paley tournament, for every p ≡ 3 (mod 4) below 60. There no
  outside point is free.

**Lemma 13.25 (half-satisfaction).** Let T be closed, R the set of pairs that carry a rule (single targets), and
e(y) = #{t ∈ T : {y, t} ∈ R}. Call y ∉ T *free* if every rule pair {y, t} with t ∈ T fires inside T. Then
  Σ_{y free} e(y) ≤ ½ Σ_{y ∉ T} e(y).

*Proof.*
- Fix a rule pair {a, b} with target τ. Let λ be the number of translates T + j containing both a and b. Exactly
  2(|T| − λ) translates contain exactly one of them (*separating* translates). Exactly |T| translates contain τ, and
  these include the λ translates containing both, since they are closed.
- So τ lies in at most |T| − λ separating translates: at most half of them.
- Count triples (y, t, j) with {y, t} ∈ R, t ∈ T + j, y ∉ T + j. Each is a rule pair with one of its separating
  translates, and at most half of them have the target inside T + j.
- If y is free for T + j, all of its triples at j have that property. Translating by −j and summing over j gives the
  claim, multiplied by |G|. ∎

**Conflict for convex sets** (exact for one pair of rules; the global count is a heuristic, and the computations
below are the evidence). Here T is an arc in ℤ_k, or a box in ℤ_m × ℤ_n (coordinatewise).
- K_T(d) is the short arc (or box) spanned by 0 and d when d ≤ u = k − |T|, and {0, d} for longer d.
- Take y ∉ T and a d with y ± d ∈ T. The pairs {y, y+d} and {y−d, y} share the offset Φ(d), and freeness of y needs
  both targets in T.
- For an arc, that needs Φ(d) ≥ ρ and Φ(d) ≤ d − ℓ. Here ℓ and ρ are the distances from y to T on either side, and
  ℓ + ρ = u + 1. This is impossible for d ≤ u. For d > u only endpoint offsets exist, and one of the two targets is y.
- Since |T| > k/2, every outside point has such d at essentially every length. So freeing one point deletes the rules
  at those lengths: in effect all rules longer than u, plus the longest short ones.
- Rule-free sets then include all sets of points pairwise more than u apart, so N(∅) is at least of order k². N(T) is
  bounded by the few points near the boundary of T.
- *Computation* (`targeted_T.cpp`). For each T, hill-climb on log₂N(T) − log₂N(∅) over closure-compatible rules,
  skipping designs with an extreme point (Prop. 13.22). Arcs: ℤ_31 with |T| = 17; ℤ_41 with |T| = 23. Boxes in ℤ_6²,
  ℤ_7², ℤ_8², ℤ_5 × ℤ_10, with |T|/k from 0.547 to 0.625, including the periodic box 8 × 5 in ℤ_8².
  - In every case the optimum has **no free point** (N(T) = 1), and the deficit log₂N(∅) − log₂N(T) is 5.0 to 7.9.
  - Maximising the number of free points alone, ignoring N(∅), gives 6 free points for the arc in ℤ_41 at
    N(∅) = 2^{15.4}, against N(T) = 2^{4.3}. It gives none for the boxes.

**Assessment.**
- Within translation-invariant private-atom designs, the two requirements pull in opposite directions:
  - closure of all translates of a set larger than half needs betweenness (Lemma 13.24);
  - betweenness makes rules at the scale of T fire only endpoints, and that rules out free points (the conflict
    above, quantified by Lemma 13.25).
- Higher-arity Horn rules do not escape this. Long-range rules still have to fire endpoints of their premise, and pure
  endpoint rules give the Boolean closure.
- No violation candidate arose. Taken with §13.12, the evidence points toward (TF) holding at least for vertex-transitive
  hub designs. Lemma 13.25 is a first exact "one half" statement of the kind such a proof would need.

### 13.14 Transitive hubs: a proof skeleton for (TF)  [proof of the reductions; the core step is open]

**Target.**
- *Setting.* A hub design D (§13.10: k hubs, q atoms, below sets, pair or Horn rules), and a group G of automorphisms
  of D that is transitive on the hubs.
- *Statement (TF_tr).* F_t ≤ ½ for all large t, where F_t = Σ_{Z∋h} N(Z)^t / Σ_Z N(Z)^t is the Frankl ratio of the
  fibre power L^{×t}. By transitivity it is the same for every hub h.
- *Why it matters.* By Theorem 13.7, a transitive design violating (TF_tr) yields Frankl counterexamples.
- *What is done.* (TF_tr) is **not proved** here. This section reduces it to one inequality (the core C below). It
  proves C outside a window of small top fibres, and so proves (TF_tr) for q ≤ 16 atoms.
- *Escape hatch (registered, not pursued).* Multi-orbit designs, where Aut(D) has several hub orbits, are not
  treated. There Lemma 13.26 fails: different orbits have different frequencies.

Notation: N_max = max_Z N(Z), ν = log₂ N_max, A = top family, B(Z) = below(Z) = ⋃_{h∈Z} below(h),
Λ(v) = Σ_{N(Z)=v} (2|Z| − k).

**Skeleton.**

| step | statement | status |
|---|---|---|
| 1 | (TF_tr) ⟺ the first non-zero level sum Λ(v), in decreasing v, is negative (or all vanish) | [proof] Lemma 13.26 |
| 2 | if some hub is extreme, then (TF_tr) holds; under transitivity, one extreme hub makes every hub extreme | [proof] Prop. 13.22 |
| 3 | large blocks (D a blow-up D_r with 2^r − 1 > 2^q): the top level has Λ(v₁) ≤ 0 | [proof] Prop. 13.23 |
| 4 | AD inequality: N(Z₁)N(Z₂) ≤ N(Z₁∩Z₂)·2^{q−\|B(Z₁∪Z₂)\|} | [proof] Lemma 13.27 |
| 5 | transitive ceiling: every top member has \|Z\|/k ≤ 1 − √(ν/q); so Λ(v₁) < 0 whenever N_max > 2^{q/4} | [proof] Cor. 13.28 |
| 6 | window: N(∅) ≥ q + 1, so the remaining case is q + 1 ≤ N_max ≤ 2^{q/4}; it is empty for q ≤ 16 | [proof] Cor. 13.28(c) |
| 7 | **core C**: in the window, with no extreme hub, the first non-zero Λ(v) is negative | **[open]** |
| 8 | assembly: steps 1, 2, 5, 6, 7 give (TF_tr) | [proof, conditional on C] Thm 13.29 |

**Lemma 13.26 (transitive reduction).** Let G act on L by automorphisms, transitively on M = {m_1, …, m_k}. Then
s_i(v) = Λ(v)/k for every i and every v. Hence (TF) holds at L, and at every fibre power of L, iff the first
non-zero Λ(v) is negative, or all Λ(v) vanish. Also F_t − ½ = Σ_v Λ(v) v^t / (2k Σ_Z N(Z)^t), so the condition is
the same as F_t ≤ ½ for all large t.

*Proof.*
- Automorphisms preserve fibres, so N(gZ) = N(Z). Hence s_{g(i)}(v) = Σ_{N(Z)=v} σ_i(g⁻¹Z) = s_i(v), and s_i(v)
  does not depend on i.
- Summing over i, using Σ_i σ_i(Z) = 2|Z| − k, gives k·s_i(v) = Λ(v).
- By definition (§13.4), (TF) fails at L iff every first non-zero s_i(v) is positive. With s_i = Λ/k this is the
  stated condition. A fibre power has fibres N^t, with the same order of levels, so the condition is the same for it.
- The formula for F_t is the same sum written out. For large t its sign is that of the first non-zero Λ(v). ∎

**Lemma 13.27 (AD inequality for hub fibres).** In every hub design (shared atoms and Horn rules allowed), for all
hub sets Z₁, Z₂:
  N(Z₁) N(Z₂) ≤ N(Z₁ ∩ Z₂) · 2^{q − |B(Z₁ ∪ Z₂)|}.

*Proof.*
- Write 𝒲(Z) = {S : B(Z) ⊆ S, tgt(S) ⊆ Z}, so N(Z) = |𝒲(Z)|.
- If S₁ ∈ 𝒲(Z₁) and S₂ ∈ 𝒲(Z₂), then S₁ ∩ S₂ ∈ 𝒲(Z₁ ∩ Z₂). This is step 3 of Prop. 13.23: tgt is monotone.
- Also S₁ ∪ S₂ lies in 𝒰 = {T : T ⊇ B(Z₁) ∪ B(Z₂) = B(Z₁ ∪ Z₂)}.
- The four functions theorem of Ahlswede–Daykin, on 2^{[q]} with α = 1_{𝒲(Z₁)}, β = 1_{𝒲(Z₂)}, γ = 1_𝒰 and
  δ = 1_{𝒲(Z₁∩Z₂)}, gives |𝒲(Z₁)||𝒲(Z₂)| ≤ |𝒰||𝒲(Z₁∩Z₂)|.
- Finally |𝒰| = 2^{q−|B(Z₁∪Z₂)|}. ∎

This is the exact form of the exchange step (step 4) of Prop. 13.23. There, the same two maps gave the tropical
inequality for witness dimensions.

**Corollary 13.28 (transitive ceiling).** Let G act on D transitively on the hubs.
- (a) Every hub set Z satisfies N(Z)² ≤ N_max · 2^{q(1−|Z|/k)²}. For a top member this reads |Z|/k ≤ 1 − √(ν/q).
- (b) If N_max > 2^{q/4}, every top member has |Z| < k/2. Hence Λ(v₁) < 0, and (TF_tr) holds.
- (c) N(∅) ≥ q + 1. So a design not covered by (b) has q + 1 ≤ N_max ≤ 2^{q/4}. This forces q ≥ 17, and the
  top members then have |Z| ≤ k(1 − √(log₂(q+1)/q)).

*Proof.*
- (a), step 1. For g ∈ G, gZ has N(gZ) = N(Z). Lemma 13.27, with N(Z ∩ gZ) ≤ N_max, gives
  N(Z)² ≤ N_max · 2^{q − |B(Z) ∪ B(gZ)|} for every g. So it suffices to show that some g has
  |B(Z) ∪ B(gZ)| ≥ q(1 − (1−σ)²), where σ = |Z|/k.
- (a), step 2. Take g uniform in G, and an atom x with orbit O_x.
  - Then Pr_g(x ∈ B(gZ)) = |B(Z) ∩ O_x| / |O_x|.
  - Every atom lies below some hub h, and h ∈ gZ implies x ∈ B(gZ). Since g⁻¹h is uniform on the hubs, this
    probability is ≥ σ.
  - Summing over orbits gives |B(Z)| ≥ σq.
- (a), step 3.
  E_g |B(Z) ∪ B(gZ)| = |B(Z)| + Σ_{x∉B(Z)} Pr_g(x ∈ B(gZ)) ≥ |B(Z)| + σ(q − |B(Z)|) ≥ σq + σ(1−σ)q = q(1 − (1−σ)²).
  Some g attains at least the mean.
- (a), top members. For a top member Z, N(Z) = N_max, so the inequality reads N_max ≤ 2^{q(1−σ)²}.
- (b) ν > q/4 gives (1−σ)² > 1/4, so σ < 1/2 for every member of A. Then Lemma 13.26 applies.
- (c) S = ∅ and the q singletons {x} lie in 𝒲(∅), since a single atom fires nothing. Then log₂(q+1) ≤ q/4 needs
  q ≥ 17. ∎

**Theorem 13.29.**
- (i) (TF_tr) holds for every hub design with q ≤ 16 atoms that has a group of automorphisms transitive on the hubs.
- (ii) For larger q, (TF_tr) holds whenever N_max > 2^{q/4}, or some hub is extreme.
- (iii) Conditional on the core C below, (TF_tr) holds for every transitive hub design.

*Proof.* Lemma 13.26 with Cor. 13.28(b, c), and Prop. 13.22. ∎

**The core C [open].** Let D be a hub design with a group transitive on the hubs, no extreme hub, and
q + 1 ≤ N_max ≤ 2^{q/4}. Then the first non-zero Λ(v) is negative.
- *What the window means.* N(∅) ≤ 2^{q/4}, so the rule hypergraph on the atoms has fewer than 2^{q/4} independent
  sets: the rules are dense. The projective-plane designs of Theorem 13.21 are inside the window: for q = 5,
  ν = 5 ≤ 31/4; for q = 7, ν = 7 ≤ 57/4. They satisfy C, with singleton top members.
- *The route proposed [conjecture]: exact exchange.* Draw (Z, S) uniformly among the witness pairs with Z ∈ A. Every
  top member has exactly N_max witnesses, so Z is uniform on A. Write Y = S ∖ B(Z), and draw two independent copies.
  The candidate inequality is
    (E)  E|Y₁ ∩ B₂| + E|Y₂ ∩ B₁| ≤ E|Y|.
  - It holds pointwise in the large-block limit (step 4 of Prop. 13.23).
  - If G is also transitive on the atoms, then μ(x ∈ B) = b ≥ σ̄ (the mean top frequency) and μ(x ∈ Y) = y > 0
    (because N_max > 1). So (E) gives 2yb ≤ y, hence σ̄ ≤ b ≤ ½. This is the top level of C. Ties σ̄ = ½ still need
    the next level.
  - Lemma 13.27 gives (E) only with the extra term Σ_x μ(x ∈ Y)² on the right: it bounds E φ(Z₁∩Z₂, S₁∩S₂) by the
    trivial ceiling instead of by E|Y|. Proving (E) needs an exact replacement for "φ* is a maximum": the
    intersection witness S₁ ∩ S₂ must not have more free atoms, on average, than a top witness.
- *What Lemmas 13.24–13.25 give inside C* (translation-invariant, private atoms). A top member T with |T| > k/2
  needs betweenness (Lemma 13.24). It needs at least log₂(k+1) free points, since N(T) ≥ N(∅) ≥ k + 1, and at most
  k/4 of them, by Cor. 13.28. Those free points carry at most half of the rule weight (Lemma 13.25). These are
  restrictions, not yet a contradiction. Closing C this way needs a lower bound on the number of free points of a
  top member that exceeds the ceiling of Cor. 13.28.
- *Relation to the literature.* For union-closed families with a transitive symmetry group, Frankl's conjecture is
  the statement that the average set size is ≥ half. Aaronson, Ellis and Leader prove it for families generated by
  the translates of one set (arXiv:2010.08795; EJC 28(2), P2.3); the general transitive case is open.
  - C is a different problem. In the hub model N(∅) ≥ q + 1, and N(Z) ≤ 2^{q−|B(Z)|}, so fibres favour small sets.
  - Atomistic lattices, where the transitive union-closed problem lives, are not hub designs.
  - I found no reduction between C and the transitive union-closed problem, in either direction.

*Check* (`computations/ad_check.py`; fibres computed twice, by `hub_search.fibres` and by the blow-up formula of
`block_tf_check.py` with r = 1, which must agree):
- `python3 ad_check.py 400 4`: Lemma 13.27 held for all pairs (Z₁, Z₂) in 196,835 random general designs (p ≤ 5,
  q ≤ 7): 20,184,978 pairs, no failure.
- In the same run, Cor. 13.28(a) held for every hub set in 196,835 random translation-invariant designs (k ≤ 6, one or
  two atom orbits), each checked for invariance, and in the Singer designs q = 2, 3. The exact integer test was
  N(Z)^{2k²} ≤ N_max^{k²}·2^{q(k−|Z|)²}.
- The top-member case of that check is vacuous at these sizes: no small translation-invariant design had a non-empty
  top member, as in §13.12.

### 13.15 Attack on the core C  [proof + computation; C stays open]

This section records one round of attack on the core C of §13.14:
- one new lemma, which constrains every top member;
- one natural route, examined and closed, with the reason;
- the first transitive search inside the window of Cor. 13.28(c).

**Lemma 13.30 (forcing).** In every hub design, let Z be a set of hubs and R ⊆ Z. Put E_R = B(Z) ∖ B(Z ∖ R), the atoms
of Z that lie only below hubs of R. Then
  N(Z ∖ R) ≥ 2^{|E_R|} · #{S ∈ 𝒲(Z) : tgt(S) ∩ R = ∅}.

*Proof.*
- Let S ∈ 𝒲(Z) with tgt(S) ∩ R = ∅, and R′ ⊆ E_R. Then S ∖ R′ ∈ 𝒲(Z ∖ R):
  - B(Z ∖ R) ⊆ S ∖ R′, because R′ is disjoint from B(Z ∖ R);
  - tgt(S ∖ R′) ⊆ tgt(S) ⊆ Z ∖ R.
- The map (S, R′) ↦ S ∖ R′ is injective: S = (S ∖ R′) ∪ E_R, since E_R ⊆ B(Z) ⊆ S, and R′ = E_R ∖ (S ∖ R′). ∎

**Corollary 13.31 (top members are forced).** Let Z be a top member, and let (Z, S) be uniform over its N_max witnesses.
Then Pr(tgt(S) ∩ R = ∅) ≤ 2^{−|E_R|} for every R ⊆ Z. In particular:
- (a) a hub h ∈ Z with an atom of its own inside Z, i.e. E_{{h}} ≠ ∅, is fired by a pair of S in at least half of the
  witnesses;
- (b) with private atoms, E|tgt(S)| ≥ |Z|/2, and N_max ≥ 2^{|Z ∖ t(Z)|}, where t(Z) is the set of hubs fired inside Z.

*Proof.* N(Z ∖ R) ≤ N_max = N(Z). For (b), sum (a) over h ∈ Z, and take R = Z ∖ t(Z) with the witness S = Z. ∎

*Role in C.*
- With private atoms and a transitive group, every hub lies in the fraction σ̄ (the mean top frequency) of A. So
  (b) gives σ̄ ≤ 2 E|tgt(S)| / k, over uniform top witness pairs. The top level of C would therefore follow from
    (C′)  E|tgt(S)| < k/4.
- C′ is a statement about the *forced* part of a top witness, not about the top member itself. It is untested in the
  window: every top witness found there so far has |tgt(S)| ≤ 1.
- Lemma 13.30 also rules out a configuration: a top member cannot contain hubs that no witness pair fires. This is
  the exact counterpart of the "half-satisfaction" of free points (Lemma 13.25). Hubs inside a top member are
  fired at least half the time, and points outside it are chosen at most half the time (S ↦ S ∖ y).

**A closed route: the m-fold AD inequality.** A natural attempt replaces Lemma 13.27 by the m-function inequality of
Rinott–Saks and Aharoni–Keich: if Π f_i(x_i) ≤ Π g_j(x_(j)), then Π Σ f_i ≤ Π Σ g_j. Here x_(j) is the set of
points lying in at least j of the x_i.
- Apply it to the witnesses S_i of m top members Z_i. Then S_(j) contains every atom lying in at least j of the
  B(Z_i), and a pair inside S_(j) lies in at least 2j − m common S_i. So tgt(S_(j)) ⊆ Z_(2j−m).
- But Z_(2j−m) ⊇ Z_(j): the order statistics *decrease* in j. So S_(j) is a witness of no single hub set. It is only
  counted by the relaxed fibre #{S ⊇ B(Z_(j)) : tgt(S) ⊆ Z_(2j−m)}, whose only general bound is 2^{q−|B(Z_(j))|}.
- With that bound the m-fold inequality is weaker than the case m = 2, for every m ≥ 3. (At first I mistook the
  relaxed fibre for N(Z_(2j−m)). That would have proved far too much, which exposed the error.)

**Counting alone cannot close C.** Take the subclass inside the window with the fewest independent sets: private
atoms, every pair of atoms fires exactly one hub, so N(∅) = q + 1 = k + 1. Let Z be a top member, D = Z^c, F ⊆ D its
free points, N = D ∖ F, and Γ the compatibility graph on F (free pairs firing inside Z), so that N(Z) = #cliques(Γ).
- Transitivity makes each hub the target of exactly (k−1)/2 pairs.
- Count the pairs that may fire into D: those touching N, plus the pairs inside F that are not edges of Γ.
  Exactly |D|(k−1)/2 pairs fire into D, and pairs inside Z or joining F to Z cannot. So
  |N|(k−1) − C(|N|,2) + C(|F|,2) − e(Γ) ≥ |D|(k−1)/2, which simplifies to e(Γ) ≤ (|N| − |F|)(k − |D|)/2.
  Hence |F| ≤ |D|/2, as in Lemma 13.25.
- This leaves room of order k² for edges of Γ, so incidence counting cannot exclude #cliques(Γ) ≥ k + 1. Closing C in
  this subclass needs the betweenness structure of Lemma 13.24, not counting.

**Computation inside the window** [evidence only; the predefined success criterion is an exact Theorem 13.7
violation].
- All the translation-invariant searches of §13.12 (k ≤ 16, private atoms) lie in the region already proved by
  Thm 13.29(i). They carry no information about C.
- `circ_tf 17 600 11 2 big` and `circ_tf 18 600 12 2 big` evaluated 605,575 and 284,547 designs. Up to two targets
  per pair are allowed, and about 5/6 of the pairs fire, so the rules are dense.
- The best designs reported have N_max = k + 1 = 18 and 19. Both are inside the window: 18 ≤ 2^{17/4} and
  19 ≤ 2^{18/4}. The program does not count how many of its designs lie inside the window.
- The top family was always {∅}, and no violation occurred.

**State of C.**
- Open.
- Proved constraints on a violating transitive design:
  - q ≥ 17, and q + 1 ≤ N_max ≤ 2^{q/4} (§13.14);
  - every top member has size at most k(1 − √(ν/q)) (Cor. 13.28);
  - every top member is half-forced (Cor. 13.31);
  - in the translation-invariant private case, betweenness (Lemma 13.24) and free points carrying at most half the
    rule weight (Lemma 13.25).
- The most promising remaining route is (C′), via an exact form of the exchange inequality (E). It needs an upper
  bound on forced sets that uses the closure of the translates, because counting provably does not suffice.

### 13.16 The crux of C, and the smallest place a violation could live  [proof + computation]

**What the top level of C really asks.** By Lemma 13.27, two top members Z₁, Z₂ of any hub design satisfy
N_max ≤ 2^{q − |B(Z₁ ∪ Z₂)|}. Since N_max ≥ q + 1 ≥ 2, the union Z₁ ∪ Z₂ is never all of [k]. So:
- the complements 𝓘 = {Z^c : Z ∈ A} form an **intersecting family**;
- quantitatively, any two members of 𝓘 share hubs carrying at least ν atoms that no member of the pair covers.

The top level of (TF) says that some hub lies in at least half of the members of 𝓘. That is false for intersecting
families in general: the lines of the Fano plane are intersecting and transitive, and each point lies in 3/7 of them.
The Fano complements (4-sets, each point in 4/7 of them) satisfy every constraint proved so far that depends only on
the family A:
- k = 7;
- the window, with r ≥ 6 private atoms per hub (ν ≤ r and N_max ≥ 7r + 1);
- Cor. 13.28, since 4/7 ≤ 1 − √(ν/q) for ν ≤ q·9/49.

So **a proof of C must use the fibre structure beyond Lemma 13.27.**

The Fano shape is excluded by betweenness, in the following general form [proof].
- Top members are closed. So if atoms x, y lie in B(Z) for some Z ∈ A, then tgt(x, y) ⊆ K_A(x, y), the intersection
  of the top members whose B contains both x and y.
- For the Fano complements with private atoms, K_A = {a, b} for atoms of hubs a, b. So every rule fires an endpoint,
  and Prop. 13.22 applies.
- With shared atoms, K_A is smaller still (often ∅), so rules must fire nothing.

The mechanism that a proof of C has to capture is this conflict:
- large top members, in a symmetric family, have small pairwise intersections of members;
- that forces the rules to fire endpoints, and so creates extreme points.

**The smallest window.** Thm 13.29 proves (TF) for transitive designs with q ≤ 16. So the smallest violations would
have k = 7 hubs and q ≥ 17 atoms; no earlier search reached that regime. `computations/window_tf.cpp` handles it:
- it computes N(Z) without enumerating 2^q atom sets, as [Z closed] × (number of independent sets of the conflict
  graph on the free atoms of Z);
- it covers Z_k-invariant designs with r atom orbits (private or shared atoms) and q = rk ≤ 64;
- it runs the exact level-sum test of Lemma 13.26 and skips designs with an extreme hub.

*Check.* The `dump` mode, compared with `hub_search.fibres` (a different program, full enumeration), agreed on
300 random designs with k ≤ 7, q ≤ 14. 109 of them had a non-trivial fibre off ∅.

*Runs* (10 minutes each; up to 2 targets per pair). Predefined success criterion: a positive first level sum.

| k | r | q | designs | violations | best log₂N(Z) − log₂N_max over \|Z\| > k/2 |
|---|---|---|---|---|---|
| 7 | 3 | 21 | 70,152,449 | 0 | −5.64 |
| 7 | 4 | 28 | 45,246,491 | 0 | −6.73 |
| 7 | 6 | 42 | 21,922,747 | 0 | −8.79 |
| 9 | 3 | 27 | 26,219,382 | 0 | −6.00 |

The objective was flat: almost no random design has a closed set larger than k/2 with a sizeable fibre, and the best
value never improved after the first seconds. So these runs are weak evidence. They show that big sets are far
from the top in random dense designs. They do not show that no engineered design reaches it.

### 13.17 The quantitative lemma for translation-invariant designs  [proof + computation; the lemma stays open]

This section builds the quantitative half of the dichotomy of §13.16 in the class where it can be stated sharply.
It does not prove C. It reformulates the lemma, proves three structural facts, settles the first two in-window
cases (17 and 19 hubs with private atoms) by two independent exhaustive programs, and locates the lemma's equality
cases, which are also the shape a counterexample would have to take.

**The class 𝒯_k.** Hubs ℤ_k, one private atom below each hub (q = k), pair rules invariant under translation (the
setting of §13.13). The pair {a, a+d} fires the hub set a + R(d), with R(−d) = R(d) − d, or carries no rule. Write:
- D ⊆ ℤ_k ∖ {0} for the set of differences that carry a rule;
- G = Cay(ℤ_k, D) for the *rule graph*, and i(·) for the number of independent sets of a graph;
- W = ℤ_k ∖ T;
- φ(d) for a single target offset, when R(d) = {φ(d)}.

Then N(∅) = i(G), and N(T) = #{S ⊇ T : every rule pair inside S fires inside T}.

**Reduction 13.32** [proof]. Suppose every closed T ∈ 𝒯_k with |T| ≥ k/2 satisfies N(T) < N(∅). Then (TF) holds
for every design in 𝒯_k.
- Single targets suffice. Pick φ(d) ∈ R(d) and set φ(−d) = φ(d) − d. This keeps the rule pairs, so N(∅) is
  unchanged. It keeps T closed, and N(T) can only grow.
- The exception is d = k/2 for even k. There the smallest invariant target set is {e, e + k/2}.
- Under the hypothesis no top member has |T| ≥ k/2. So Λ(N_max) < 0, and Lemma 13.26 applies. ∎

So the quantitative lemma needed in 𝒯_k is **N(T) < N(∅) for closed T with |T| ≥ k/2.** Two sharper forms were
tested:
- **(P)** k·N(T) ≤ 2(N(∅) − 1).
- **(Q)** N(T) ≤ i(G[W]), the number of rule-free subsets of the complement. (Q) implies the lemma, because
  N(∅) ≥ i(G[W]) + |T|: the singletons of T are rule-free.

**The size condition is essential** [proof]. The Singer lattices of Thm 13.21 lie in 𝒯_p and have a complete rule
graph. So i(G[W]) = |W| + 1 = p, while N({0}) = 2^q. Hence (Q) fails for T = {0} at q = 5 (32 > 31) and q = 7
(128 > 57). Neither (P) nor (Q) can hold for small T, and the lemma above asks for neither there.

**Lemma 13.33 (φ-closure)** [proof]. Call A ⊆ ℤ_k *φ-closed* if φ(d) ∈ A for every d ∈ A ∩ D. Then:
- (a) T is closed ⟺ T − t is φ-closed for every t ∈ T;
- (b) y ∉ T is free (T ∪ {y} fires only inside T) ⟺ T − y is φ-closed;
- (c) S = T ∪ X (X ⊆ W) is counted by N(T) ⟺ for every y ∈ X, φ(d) ∈ T − y for every d ∈ D ∩ (S − y).

*Proof.* The pair {y, y+d} fires y + φ(d), so it fires inside a set U iff φ(d) ∈ U − y. Apply this to every pair
with one end at t ∈ T or y ∈ X. ∎

So the free points are the positions y ∉ T at which the translate T − y lies in the closure system of φ-closed
sets. That system is closed under intersection and depends on φ alone.

**Corollary 13.34 (basin)** [proof]. Let Z₀ ⊆ D be the *basin of 0*: the set of d whose φ-orbit d, φ(d), φ²(d), …
(continued while it stays in D) reaches 0. If S = T ∪ X is counted by N(T) and y ∈ X, then S ∩ (y + Z₀) = ∅.
Consequences:
- X is independent in Cay(ℤ_k, Z₀ ∪ −Z₀);
- every free point y has y + Z₀ ⊆ W ∖ {y}, so free points exist only if |Z₀| ≤ |W| − 1;
- an endpoint rule puts one of ±d into Z₀, since φ(d) = d forces φ(−d) = 0;
- so free points need third-party rules whose orbits avoid 0. This is the quantitative form of the
  "betweenness ⇒ endpoints ⇒ no free points" conflict of §13.13.

*Proof.* y is free, since T ∪ {y} ⊆ S. By Lemma 13.33(b),(c), every d ∈ D ∩ (S − y) has φ(d) ∈ T − y. T − y is
φ-closed, so the whole orbit stays in T − y. And 0 ∉ T − y. ∎

**Lemma 13.35 (half cover)** [proof]. If D ≠ ∅, every S = T ∪ X counted by N(T) has |X| ≤ |W|/2.

*Proof.* Fix a rule class d and put Y = W ∖ X.
- If 2d ≠ 0, the k pairs {a, a+d} have targets a + φ(d), and these are all distinct. For each w ∈ W, the pair
  firing w is not inside S, so it meets Y. Each point lies in exactly two pairs of the class, so |W| ≤ 2|Y|.
- If 2d = 0, each coset {c, c + d} is the target set of exactly one pair. Every coset that meets W gives a pair
  meeting Y, and each point of Y lies in one pair. ∎

*Sparse end.* With one rule class, G is a union of cycles (or a perfect matching), so i(G) ≥ 4^{k/3}. Lucas numbers
satisfy L_n ≥ 4^{n/3} for n ≥ 3. Lemma 13.35 gives N(T) ≤ 2^{|W|} ≤ 2^{k/2} < 4^{k/3}. So the lemma is about dense
rule graphs, and that is where the data put its equality cases.

**Theorem 13.36 (first in-window cases)** [proof, computer-assisted by two independent programs]. (TF) holds for
every hub design with k = 17 or k = 19 hubs, one private atom below each hub, pair rules, and a hub-transitive
automorphism group.

*Proof.*
- k is prime, so a transitive group contains an element of order k. That element is a k-cycle on the hubs, and
  it moves the private atoms with their hubs. After relabelling, the design lies in 𝒯_k.
- For every closed T with |T| ≥ k/2, and every single-target rule system that closes T, both `pexact.cpp` and
  `pcheck.cpp` find N(T) < N(∅). The two programs differ in:
  - symmetry reduction (rotations and units, against rotations only);
  - the closure test (K_T, against all pairs of T);
  - the counting (brute force over subsets, against free points with an independent-set recursion).
- Reduction 13.32 finishes. ∎

These are the first cases of C *inside* the window: q = k ≥ 17, beyond Thm 13.29. They are small cases. Their value
is that the same exhaustive data locate the equality cases of the lemma.

*Computation* (exact integers). The k ≤ 16 rows are checks only; Thm 13.29 already covers them.

| k | T classes (\|T\| ≥ k/2) | (T, design) pairs | N(T) ≥ N(∅) | max N(T)/N(∅) | min slack of (P) | (Q) |
|---|---|---|---|---|---|---|
| 5–14 | — | ≤ 1.5 × 10⁷ per k | 0 | ≤ 1/4 | k (never tight) | holds |
| 15 | 183 (pcheck: 1,095) | 9,175,928 (pcheck: 16,098,237) | 0 | 1/8 | **0** | holds |
| 16 | 410 | 356,817,745 | 0 | 2/17 | **0** | not run |
| 17 | 260 (pcheck: 3,855) | 5,735,286 (pcheck: 66,025,611) | 0 | 1/9 | **0** | holds |
| 19 | 804 (pcheck: 13,797) | 56,751,273 (pcheck: 737,220,933) | 0 | 1/10 | **0** | holds |

(Q) was also checked for *all* T (not only |T| ≥ k/2) up to k = 11, exhaustively. It never failed below the
Singer range; the first failure is the Singer one at k = 31. Hill-climbing over all T, maximising
log₂N(T) − log₂ i(G[W]) (`tsweep`, k = 13–19), found no violation.

**The equality cases of (P), and the blueprint they give.** In the range computed (k ≤ 19), (P) is tight exactly at:
- k = 15: T = {0,1,2,3,5,6,10,11} and T = {0,1,2,4,5,7,10,12};
- k = 16: T = {0,1,2,3,4,5,8,11} (mask 93f; the rule at d = 8 fires a pair {e, e+8});
- k = 17: T = {0,1,2,3,4,5,6,8,12} (mask 127f);
- k = 19: T = {0,1,…,7,10,13} (mask 24ff).

In each case:
- the rule graph is **complete** (D = ℤ_k ∖ {0}), so N(∅) = k + 1;
- T has exactly **one** free point, so N(T) = 2.

Example (checked a third time by direct enumeration): k = 15, T = {0,1,2,3,5,6,10,11},
φ(1, …, 7) = (0, 0, 3, 4, 5, 5, 0), free point 12. Only the class d = 6 fires a third point.

A complete system has i(G) = k + 1, so (P) there says *at most one free point*. That holds exhaustively for k ≤ 19.
`tsweep` with COMPLETE=1 (all T with k/2 < |T| ≤ k/2 + 3, k = 21, 23) never found two.

This is the sharp form of the blueprint:

> **(Ext)** Find a complete translation-invariant rule system on ℤ_k (k odd), a closed T with |T| > k/2, and
> m ≥ log₂(k + 2) points outside T such that T together with any subset of them fires only inside T.

Such a T would have N(T) ≥ 2^m > k + 1 = N(∅). If the translates of T are then the whole top family, the first
level sum is positive. That is a (TF) violation, and by Theorem 13.7 a Frankl counterexample, still to be confirmed
by the exact level-sum test.
- The Singer planes realise exactly this star (m = q mutually compatible free points) on the base T = {0}.
- The question is whether a base larger than half can carry one.
- Lemma 13.33 says what that needs: T − y must be φ-closed for m + |T| positions y. Cor. 13.34 says that the
  φ-orbits of T − y must avoid 0, i.e. third-party rules whose iteration never collapses to an endpoint.
- So far, every complete system with |T| > k/2 admits at most one free point.

**What a proof has to show.** In the dense regime, free points of a large T are scarce. The data say the trade is
exact at the extreme: one free point against a complete rule graph. A proof of C in 𝒯_k would follow from either of
these, both open:
- **(Q) for |T| ≥ k/2.** It would also give (Q) a clean meaning: the rule-free subsets of W already outnumber
  everything T can absorb.
- **The complete-system bound** "at most one free point when |T| > k/2", combined with an interpolation in D.
  Lemma 13.35 handles the sparse end; the complete bound would handle the dense end.

Neither is proved here. The multi-orbit and shared-atom designs of §13.16 are outside 𝒯_k. Random tests there
(`q1_multi.cpp`: k ∈ {3, 5, 7}, up to six atom orbits, q ≤ 20, up to three targets per pair, 2,040 designs) found no failure of
the analogue N(Z) ≤ #{rule-free subsets of the atoms outside B(Z)}. That is weak evidence, since random designs
rarely have large closed sets.

### 13.18 The dense complete case: at most one free point  [proof + computation; the general statement stays open]

> **Correction (§13.20).** The proposition (F1) below is **false**: Counterexample 13.45 has k = 359 (prime) and
> three jointly free points. The lemmas and theorems of this section are implications and remain valid. The exact
> data (k ≤ 33) are correct but too small to see the counterexamples.

This section attacks the single proposition that §13.17 isolates at the dense end:

> **(F1)** Let φ be a complete translation-invariant rule system on ℤ_k (k odd) and T a φ-closed set with
> |T| = m > k/2. Then T has at most one free point.

(F1) is still open. This section proves four things:
- (F1) splits into independent conditions, one per difference class (Lemma 13.37);
- those conditions have a clean form on the complement (Lemma 13.38);
- (F1) holds when T is an arithmetic progression (Lemma 13.39);
- (F1) holds when T has few betweenness classes, for prime k (Theorem 13.40).

It also verifies (F1) exactly for every odd k ≤ 31, with two independent programs. Finally it records the structure
the data show, which is stronger than (F1).

Notation: H = (k−1)/2, W = ℤ_k ∖ T, n = |W| = k − m ≤ H, so m − H ≥ 1. A *class* is a pair ±d, d ∈ {1, …, H}.
Recall that the pair {a, a+d} fires a + φ(d), and φ(−d) = φ(d) − d.

**Lemma 13.37 (per-class decoupling)** [proof]. For a class d and y ∈ W put:
- L_d(T) = T ∩ (T − d);
- K_T(d) = {c : L_d(T) + c ⊆ T};
- O(y, d) = {c ∈ K_T(d) : (y + d ∈ T ⇒ y + c ∈ T) and (y − d ∈ T ⇒ y − d + c ∈ T)}.

Then:
- (a) φ closes T ⟺ φ(d) ∈ K_T(d) for every class d;
- (b) φ closes T and frees y ⟺ φ(d) ∈ O(y, d) for every d;
- (c) φ closes T and frees both y₁ and y₂ ⟺ φ(d) ∈ O(y₁, d) ∩ O(y₂, d) for every d.

*Proof.* By Lemma 13.33, each condition says that certain pairs fire into T:
- for (a), the pairs inside T;
- for (b), the pairs inside T ∪ {y}. Those with an end at y are {y, y+d} with y + d ∈ T, firing y + φ(d), and
  {y−d, y} with y − d ∈ T, firing y − d + φ(d);
- for (c), the pairs of (b) for y₁ and for y₂. The pair {y₁, y₂} is not involved.

The pair {a, a+d} is governed by φ(d) alone, because φ(−d) = φ(d) − d names the same target. ∎

So φ can be chosen class by class.
- Call y **freeable** if every O(y, d) is non-empty.
- Call y₁, y₂ **compatible** if every O(y₁, d) ∩ O(y₂, d) is non-empty.
- **(F1) ⟺ no two freeable points of T are compatible.**

The endpoint options 0 and d always lie in K_T(d).
- *Hard class.* Call d hard for y if y ± d ∈ T. Then neither endpoint lies in O(y, d): c = 0 would fire y from
  {y, y+d}, and c = d would fire y from {y−d, y}.
- *Non-hard class.* Here an endpoint does lie in O(y, d). If y + d ∈ T, take d. If y − d ∈ T, take 0. If neither
  holds, either endpoint works.

Hence **y is freeable ⟺ every hard class of y has a third-party option in O(y, d)**.

Write B(T) = {d : K_T(d) ⊄ {0, d}} for the *betweenness classes* and b = |B(T)|. They are the classes in which T
admits a third-party rule.

The soft classes of y are the classes of the elements of (W − y) ∖ {0}, and there are at most n − 1 of them. So y
has at least H − (n − 1) = m − H hard classes. Hence:

*Corollary.* A freeable point needs b ≥ m − H.

**Lemma 13.38 (complement form)** [proof]. Write W_y = W ∖ {y}. Then:
- c ∈ K_T(d) ⟺ W − c ⊆ W ∪ (W − d);
- c ∈ O(y, d) ⟺ W − c ⊆ W_y ∪ (W_y − d).

Equivalently, let Q_d = {−φ(d), d − φ(d)}: this is the pair that fires 0, and x + Q_d is the pair that fires x.
Then:
- T is closed ⟺ every pair x + Q_d with x ∈ W meets W;
- y is free ⟺ every such pair meets W ∖ {y}.

*Proof.* The d-pair firing w is {w − c, w − c + d}. It fires w ∈ W inside a set S exactly when both of its points lie
in S. Apply this with S = T for K_T(d), and with S = T ∪ {y} for O(y, d), and use Lemma 13.37. ∎

So freeability and compatibility ask a translate of W to fit inside a one-step thickening of W with one or two
points removed.
- For a hard class of y, W_y ∪ (W_y − d) = (W ∪ (W − d)) ∖ {y, y − d}.
- Every statement here is invariant under the affine maps x ↦ ux + v (u a unit). They permute the classes and map
  complete translation-invariant systems to complete translation-invariant systems.

**Lemma 13.39 (arc lemma)** [proof]. Let T be an arithmetic progression {s, s+g, …, s+(m−1)g} whose step g is a
unit, with m > k/2. Then T has no freeable point. In particular (F1) holds for T.

*Proof.*
1. Apply x ↦ g⁻¹(x − s). Now T = [0, m−1] and W = [m, k−1], an arc of n ≤ H consecutive points.
2. Fix y = m + i ∈ W, 0 ≤ i ≤ n − 1. The class d = n is hard for y: the differences w − y (w ∈ W) lie in
   [−(n−1), n−1], and ±n do not, since n ≤ H.
3. For a hard class, Lemma 13.38 asks for c with W − c ⊆ A ∖ {y − n, y}, where A = W ∪ (W − n) = [m−n, m+n−1].
4. A is an arc of 2n ≤ k − 1 points. So the run W − c of n consecutive points must be one of the sub-arcs
   [m−n+j, m−1+j], 0 ≤ j ≤ n.
5. The holes are y − n = m − n + i and y = m + i. A sub-arc with j ≤ i contains the first hole, and one with
   j ≥ i + 1 contains the second.
6. So O(y, n) = ∅, and y is not freeable. ∎

**Theorem 13.40 (betweenness budget)** [proof]. Let y₁ ≠ y₂ be compatible freeable points of T, and e = y₂ − y₁.
Then

  |W ∖ (W + e)| ≤ b − (m − H).

The left side counts the e-runs of W: the maximal runs w, w+e, w+2e, … inside W, where a full coset of ⟨e⟩ inside
W counts as zero runs. Consequently:
- if k is prime, then b ≥ m − H + 2;
- so for prime k, (F1) holds for every T with b ≤ m − H + 1.

*Proof.*
1. Fix a common φ and put A_i = T − y_i. Then 0 ∉ A_i.
2. Take a class d ∉ B(T). Then φ(d) ∈ {0, d}.
   - If φ(d) = 0, then 0 ∈ O(y_i, d) forces y_i + d ∉ T. So d ∉ A₁ ∪ A₂.
   - If φ(d) = d, then −d ∉ A₁ ∪ A₂ in the same way.
3. So A₁ ∪ A₂ meets each non-B class in at most one element, and each B-class in at most two. Hence
   |A₁ ∪ A₂| ≤ (H − b) + 2b = H + b.
4. A₁ ∩ A₂ = (T ∩ (T − e)) − y₁. By inclusion–exclusion, |T ∩ (T − e)| = k − 2n + r, where r = |W ∩ (W − e)|.
5. So |A₁ ∪ A₂| = 2m − (k − 2n + r) = k − r ≤ H + b, which gives r ≥ H + 1 − b.
6. Therefore |W ∖ (W + e)| = n − r ≤ n − H − 1 + b = b − (m − H).
7. Prime k. Then ⟨e⟩ = ℤ_k and ∅ ≠ W ≠ ℤ_k, so W has ρ ≥ 1 e-runs.
   - If ρ = 1, W is an arc in the e-order. Then T is an e-progression and has no freeable point by Lemma 13.39.
   - So ρ ≥ 2, and b ≥ m − H + 2. ∎

For composite k, ρ = 0 is possible: W can be a union of cosets of ⟨e⟩. The data below show that freeable pairs do
occur there, with e a non-unit.

**Computation 13.41** [computation, exact, two independent programs]. `free_sep.cpp` works with bitmasks:
- it computes K_T(d) and O(y, d) by Lemma 13.37;
- it takes T up to rotation, keeping the smallest mask with bit 0 set.

`free_check2.cpp` is written independently:
- it tests every c ∈ ℤ_k against every pair of T ∪ {y₁, y₂} except {y₁, y₂};
- it takes the lexicographically largest rotation as representative.

The two programs agree on every count below. "Freeable distribution" counts the T (up to rotation) with exactly 1
or exactly 2 freeable points. No T had more than 2.

| k | T classes, \|T\| > k/2 | T with 1 freeable point | T with 2 freeable points | compatible pairs |
|---|---|---|---|---|
| 15 | 1,095 | 0 | 12 | 0 |
| 17 | 3,855 | 16 | 0 | 0 |
| 19 | 13,797 | 36 | 0 | 0 |
| 21 | 49,939 | 66 | 36 | 0 |
| 23 | 182,361 | 154 | 0 | 0 |
| 25 | 671,091 | 360 | 160 | 0 |
| 27 | 2,485,533 | 756 | 90 | 0 |
| 29 | 9,256,395 | 1,456 | 0 | 0 |
| 31 | 34,636,833 | 2,790 | 0 | 0 |
| 33 | 130,150,587 | 5,430 | 390 | 0 |

So **(F1) holds for every odd k ≤ 33**. (The k = 33 row was added later: `free_sep` 534 s, `free_check2` 2,202 s, in agreement.) Further facts from the same runs:
- *Prime k.* There is never more than one freeable point, compatible or not.
- *Composite k.* The two freeable points always differ by a non-unit e: gcd(e, k) = 5, 7, 5, 9, 11 for k = 15, 21,
  25, 27, 33, so ⟨e⟩ has order 3, 3, 5, 3, 3. Every such pair is separated by a class lying in ⟨e⟩.
  - For k = 15, 21, 27 and 33 it is the class of e itself, and that is the only separating class. At k = 33
    all 390 pairs have e = 11.
  - For k = 25 the class of 2e separates all 160 pairs. It is the only separating class in 80 of them. In 40 the
    class of e also separates, and in the remaining 40 exactly one other class does.
- *Freeable points only at the bottom of the window.* Every T with a freeable point has |T| ∈ {(k+1)/2, (k+3)/2}.
  For example, k = 29 has 1,400 such T at |T| = 15 and 56 at |T| = 16.
- *Coverage of Theorem 13.40.* Among the T with a freeable point, b ≤ m − H + 1 holds for 16/16 (k = 17), 18/36
  (k = 19), 66/154 (k = 23) and 504/1456 (k = 29). For these T the theorem proves (F1) without computation. In
  the data b ranges from 1 to 8.
- *Near-compatible pairs* (`free_near.cpp`, prime k = 13, 17, 19). This counts the pairs y₁, y₂ ∈ W, freeable or
  not, over all closed T with |T| > k/2. Every pair fails in **at least two** classes, never just one. The pairs
  that fail in exactly two have W either an arithmetic progression or a union of two e-runs. Their two failing classes are
  always {λe, (λ+1)e}: in e-coordinates with y₁ = 0, these are the classes z − y₁ and z − y₂ of a single point z
  on the e-line.
- *Arc lemma.* `arccheck.py` also checked Lemma 13.39 directly for every odd k ≤ 31 and every m > k/2.

**What remains open, precisely.** Theorem 13.40 leaves the T whose betweenness count exceeds the budget by at least
2. For these, W has at most b − (m − H) e-runs but is otherwise unconstrained. In the data, freeable T have W split
into 3 to 6 runs in *every* direction, so W is not near an arithmetic progression. Hence neither the arc lemma nor
Kneser-type stability alone will close the gap. The data suggest two sharper statements, both open:
- **(F1-prime)** For prime k, a closed T with |T| > k/2 has at most one freeable point. This drops compatibility
  entirely and is exact for k ≤ 31.
- **(F1-coset)** For any odd k, two freeable points y₁, y₂ have y₂ − y₁ a non-unit, and some class inside
  ⟨y₂ − y₁⟩ separates them.

(F1-coset) implies (F1) at once, and it reduces (F1) to the cosets of a proper subgroup. The natural line of attack
is to show that freeability at two points of one e-line forces a third-party option that Lemma 13.38 forbids in
class 2e or e. This is where the effort should go next.

### 13.19 Counting free points by sumsets  [proof + computation; (F1) is refuted in §13.20]

> The two-run lemma conjectured here is proved in §13.20 (Theorem 13.44).

§13.18 bounds pairs of free points. This section bounds *all* free points of one rule system at once, using
Cauchy–Davenport, Vosper and Kneser. It then isolates the next structural step, the two-run lemma, which is verified
far beyond the exhaustive range but not yet proved.

Fix a complete translation-invariant φ closing T, |T| = m > k/2. Notation:
- F = F_φ is the set of free points, r = |F|. By Lemma 13.33, N(T) = #{X ⊆ F jointly free} ≤ 2^r;
- Z₀ is the basin of 0 (Cor. 13.34), and R_φ = ℤ_k ∖ ({0} ∪ Z₀) is the *non-basin set*;
- b_φ is the number of classes where φ(d) ∉ {0, d}. Then b_φ ≤ b.

**Theorem 13.42 (sumset bound)** [proof].
- (a) T − F ⊆ R_φ, and |R_φ| ≤ H + b_φ.
- (b) Prime k: r ≤ |R_φ| − m + 1. If moreover r ≥ 2 and |T − F| ≤ k − 2, then r ≤ |R_φ| − m. In particular,
  r ≥ 2 forces |R_φ| ≥ m + 2 and b_φ ≥ m − H + 2.
- (c) Any odd k. Let P be the stabiliser of T − F. Then:
  - F lies in P-cosets contained in W, that is, F ∩ (T + P) = ∅;
  - |F + P| ≤ |R_φ ∖ P| − |T + P| + |P|.

  If P = {0}, the bound of (b) holds: r ≤ |R_φ| − m + 1.

*Proof.*
- (a) Let y ∈ F. By Cor. 13.34, T − y avoids Z₀, and 0 ∉ T − y because y ∉ T. Take an endpoint class d (φ(d) = 0
  or φ(−d) = 0). Then one of ±d lies in Z₀. So R_φ contains at most one element of each endpoint class and at
  most two of each other class, which gives |R_φ| ≤ H + b_φ.
- (b) T − F = T + (−F) ⊆ R_φ, and |R_φ| ≤ k − 1.
  - Cauchy–Davenport: m + r − 1 ≤ |T − F| ≤ |R_φ|, which is the first bound.
  - Suppose r ≥ 2 and |T − F| = m + r − 1 ≤ k − 2. Vosper's theorem makes T an arithmetic progression, with unit
    step since k is prime. Lemma 13.39 then says T has no freeable point, which contradicts r ≥ 2. So
    |T − F| ≥ m + r.
- (c) Kneser: |T − F| ≥ |T + P| + |F + P| − |P|.
  - T − F is P-periodic and misses 0, so it misses P. Hence T − F ⊆ R_φ ∖ P, which gives the inequality.
  - If y ∈ F ∩ (T + P), say y = t + p, then t − y = −p ∈ (T − F) ∩ P, a contradiction. ∎

Remarks.
- Theorem 13.40 is the case r = 2 of (b), stated with b in place of |R_φ| − H. The new content is that (b)
  bounds every r.
- For the counting lemma of §13.17 in the complete case, N(T) ≤ 2^r ≤ 2^{|R_φ| − m + 1}. So N(T) < N(∅) = k + 1
  holds as soon as |R_φ| − m + 1 < log₂(k + 1).
- (c) is the dichotomy behind the composite data of Computation 13.41. Either the sumset T − F is aperiodic and
  the prime-case bound holds, or F lives in cosets of a proper subgroup P that avoid T + P.

**The excess cannot be bounded alone** [computation]. Write σ = b − (m − H). Over *all* T with |T| > k/2, σ
reaches H − 2: 6 at k = 17, 7 at k = 19, 9 at k = 23 (`bdist`, exhaustive). Over the T that have a freeable
point, σ ∈ {1} (k = 17), {0, 2} (k = 19) and {0, 2, 4} (k = 23). So Theorem 13.42 needs structural input beyond
counting classes.

**A natural candidate fails** [computation]. "At most one y ∈ W has all its hard classes in B" is false:
- k = 17 has T with 2, 3, 4 and 8 such points;
- k = 19 has up to 9;
- yet at most one of them is ever freeable.

So uniqueness lives in the finer option sets O(y, d), not in which classes are betweenness classes.

**Two-run lemma** [conjecture; exhaustive check for every odd k ≤ 81]. *If W is the union of two runs of a
unit step g, then T has no freeable point.*

`tworun` and `tf3` check it over all two-run configurations, for every odd k ≤ 81: run lengths a, b, gaps p, q,
and every y ∈ W. The check comes with an explicit certificate. Scale so that g = 1, let y be at offset i in a run
of length ℓ, and let n = |W|. Then one of the four classes n, i + 1, ℓ − i, H is hard for y and has
O(y, d) = ∅. Data on the four candidates:
- in every configuration at least one of them is hard;
- the half-step class H (2H ≡ −1, i.e. d = −g/2) has *never* had an option when it is hard. It is hard for about
  75% of the points;
- the other three each have rare exceptions (hard with an option), covered by the remaining candidates.

The single-run case is Lemma 13.39, where the certificate is the class n.

**Lemma 13.43 (half-step class, separated case)** [proof]. Let W = I₁ ∪ I₂ be two runs of step 1, of lengths
ℓ₁, ℓ₂, and let y ∈ I₁ be at offset i. Let δ = (k+1)/2, so 2δ = 1 and ±δ is the class H.

Multiply by 2. Then each I_j becomes a run Iⱼ* of step 2, and Ãⱼ = Iⱼ* ∪ (Iⱼ* − 1) is a solid arc of 2ℓⱼ
points. Assume that Ã₁ and Ã₂ are separated by at least two points on both sides. If the class H is hard for y,
then O(y, H) = ∅.

*Proof.*
1. After doubling, H is the class 1 and y* = 2y. Hardness says y* ± 1 ∉ W*.
2. By Lemma 13.38 we need c with W* − c ⊆ (Ã₁ ∪ Ã₂) ∖ {y* − 1, y*}.
3. The two holes are consecutive points of Ã₁. They cut Ã₁ into solid pieces of 2i and 2ℓ₁ − 2i − 2 points.
4. A run of step 2 cannot cross two consecutive holes, nor a gap of two or more points. So each of
   I₁* − c (span 2ℓ₁ − 1) and I₂* − c (span 2ℓ₂ − 1) lies in one piece. The pieces are the two parts of Ã₁ and
   the arc Ã₂ of 2ℓ₂ points.
5. Both parts of Ã₁ are shorter than 2ℓ₁ − 1, so I₁* − c ⊆ Ã₂. This forces ℓ₁ ≤ ℓ₂.
6. If I₂* − c lies in a part of Ã₁, then 2ℓ₂ − 1 ≤ 2ℓ₁ − 2, so ℓ₂ < ℓ₁. Contradiction.
7. If I₂* − c also lies in Ã₂, then W* lies in a window of 2ℓ₂ points. Then Ã₁ ∪ Ã₂ lies in a window of
   2ℓ₂ + 1 < 2ℓ₁ + 2ℓ₂ points, so the two arcs overlap. This contradicts the separation. ∎

In the remaining *overlapping case*, Ã₁ and Ã₂ meet or come within one point of each other. This happens exactly
when W has two points at distance δ − 1, δ or δ + 1. It is the majority of configurations: at k = 41 the class H
is hard in 19,380 separated and 28,500 overlapping cases (`caseA`). The data say H has no option there either, but
the argument above does not cover it. It needs the interleaving of I₁* and I₂* inside one solid arc.

*Consequences once the two-run lemma is proved* [proof, conditional on it]. Prime k, r ≥ 2.
- r = 2. Here T − F = (T ∪ (T − e)) − y₁, and its size is m + ρ_e, where ρ_e is the number of e-runs of W. Two
  runs are excluded, so ρ_e ≥ 3 and |R_φ| ≥ m + 3.
- r ≥ 3. Suppose |T − F| = m + r and 7 ≤ m + r ≤ k − 4. The Hamidoune–Rødseth theorem puts T inside a
  progression of length m + 1 with unit step. Then W is an arc of n − 1 points plus one point, which has at most
  two runs, and T has no freeable point. So |T − F| ≥ m + r + 1.
- Together: r ≤ max(2, |R_φ| − m − 1), and r ≥ 2 needs |R_φ| ≥ m + 3.

Among the T with a freeable point, σ ≤ 2 already holds at:
- k = 19: 36/36;
- k = 23: 132/154 (`bdist`).

So the two-run lemma would settle (F1) for all of these by proof alone, against 18/36 and 66/154 today.

**Where this leaves (F1).** The proved bounds are:

  r ≤ |R_φ| − m + 1, and r ≤ |R_φ| − m once r ≥ 2 (prime k).

In the data (k ≤ 29), freeable W have at least three runs in every direction. So equality-type inverse theorems
(Vosper, Hamidoune–Rødseth) can push the bound down by one step each, but not to r ≤ 1. What is missing is an inequality
of the form

  |R_φ| ≤ m + (something forced by the option sets),

that is, a bound on the non-basin set in terms of T. The data say it should be sharp: no T with |T| > k/2
(k ≤ 31) has two compatible free points.

### 13.20 (F1) is false; the two-run lemma is a theorem; the corrected dense-end target  [proof + computation]

**Theorem 13.44 (two-run lemma)** [proof, computer-assisted, all odd k]. Let W = ℤ_k ∖ T be the union of two runs
of a unit step g, with |T| > k/2. Then T has no freeable point.

The certificate is explicit. Scale to g = 1, and let y be at offset i in a run of length ℓ. Then one of the
classes i + 1, ℓ − i, H is hard for y and has O(y, d) = ∅.

*Proof.* Translate so that the first run starts at 0. The statement is then a sentence of Presburger arithmetic in
k = 2h + 1, the two run lengths, the two gap lengths, y and the options c. Membership in T and W is a finite
disjunction of linear constraints, because every quantity involved is less than 3k.

`computations/smt/tworun_z3.py` asks for a counterexample:

  parameters, y, c₁, c₂, c₃ with ∀x: for each candidate d_j, not hard, or L_{d_j}(T ∪ {y}) + c_j ⊆ T.

Two independent solvers report `unsat`: z3 in 4.5 s, and cvc5 in 55 s on the SMT-LIB export.

The encoding is faithful:
- for each fixed k ≤ 81 it agrees with the brute-force program `tworun_check.cpp`;
- dropping any one of the three certificate classes makes it satisfiable, and each model is a genuine
  configuration where only the dropped class kills y, confirmed by brute force;
- with the hardness hypothesis removed it is satisfiable.

The same method proves the half-step statement: for two-run W and any y ∈ W, the class H has no third-party option
in O(y, ·) at all (`halfstep_z3.py`, z3 and cvc5). This extends Lemma 13.43 to the overlapping case. ∎

Consequently the conditional consequences listed in §13.19 hold. For prime k, two compatible free points need
|R_φ| ≥ m + 3, and r ≥ 3 free points give r ≤ |R_φ| − m − 1 under the Hamidoune–Rødseth range conditions.

**Counterexample 13.45 to (F1)** [proof by verified example]. Take k = 359 (prime) and

  W = [0, 22) ∪ [177, 299) ∪ [311, 342),  T = ℤ₃₅₉ ∖ W,  |T| = 184 > 359/2.

Define the complete translation-invariant rule system by φ(d) for d = 1, …, 179 (the pair {a, a+d} fires a + φ(d)):

  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30
  31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43
  43, 43, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 40, 41, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43
  43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43
  43, 43, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150
  151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 0, 0, 0

Then T is closed, and each of 0, 1, 2 is free for this one φ. So T has three free points.

Verification:
- `computations/phi_out.py` enumerates every pair of T ∪ {y} directly;
- `computations/verify_pair.cpp` is an independent brute force over every class and every c: no class separates
  0 and 1, or 0 and 2;
- `computations/freeset.cpp` uses bitset option sets.

The same holds at k = 363 = 3·11², with W = [0, 25) ∪ [184, 306) ∪ [315, 349), |T| = 182, and four jointly free
points 2, 3, 4, 5.

Hence the following are all **false**:
- (F1), and its sharper forms (F1-prime) and (F1-coset) of §13.18. At k = 363 the freeable points 2 and 3 differ
  by a unit;
- the inequality (P) of §13.17 in the complete case: there k·N(T) ≤ 2(N(∅) − 1) means N(T) ≤ 2.

The exhaustive range (k ≤ 33) was simply too small. Every proved statement of §§13.17–13.19 stands, since each is
an implication.

**How it was found.** For an adjacent pair y, y + 1 in a W with three runs, `cegar3.py` grows a family of linear
candidate classes, adding a class from the pool whenever the exact interval checker `ivcheck.py` finds one that
separates the model. The first model with no separating class at all was this k = 363 configuration.
`scan3.cpp` then found prime instances in proportional neighbourhoods. The smallest k carrying a compatible pair is
not known: it lies between 35 and 359.

**Mechanism.** In the k = 359 example, T = A ∪ B ∪ C is one long run A = [22, 177) and two short runs
B = [299, 311) and C = [342, 359).
- Classes d up to about 20 take φ(d) = 0. For a free point y in the first gap W₁ = [0, 22), y + d stays in W₁.
- Classes from about 20 to 43 take the endpoint d: y − d lies in W₃ = [311, 342).
- Classes from 44 to about 122 take the third-party offset φ(d) ≈ 39–43. That offset carries B across W₃ into C,
  and C across W₁ into A, so T stays closed. For y it lands in A.
- The largest classes are again endpoint classes, absorbed by the long gap W₂ (length 122 ≈ k/3) through y ± d.

The free points form an interval inside W₁. `scan3.cpp` scanned the proportional neighbourhood of this shape
(each parameter within ±3 of k/363 times its value at k = 363):

| k | valid configurations | with ≥ 2 jointly free points |
|---|---|---|
| 359 | 7,497 | 5,194 |
| 367 | 11,074 | 6,521 |
| 373 | 9,310 | 6,195 |

The number of jointly free points goes up to 6 (about 100 configurations at each k).

**What survives: N(T) stays small.** For both examples, the exact maximum of N(T) over every φ closing T is
1 + |F|:
- N(T) = 4 at k = 359, against N(∅) = 360;
- N(T) = 5 at k = 363, against N(∅) = 364.

(`maxN.cpp` searches all families of subsets of the freeable set with a common option per class.) No two free
points can be absorbed *together*.

In the 80 richest configurations of the scans (5 or 6 jointly free points), `scan3b.cpp` found **no jointly
absorbable pair**: no X = {y, y'} with every pair inside T ∪ X firing into T.

So the counting lemma of §13.17, N(T) < N(∅), is untouched, and so is the alternative sharp form (Q). In the
complete case (Q) reads N(T) ≤ i(G[W]) = |W| + 1: here 4 ≤ 176 and 5 ≤ 182.

**The corrected dense-end target.**

> **(F2)** In a complete translation-invariant system, a closed T with |T| > k/2 has no jointly absorbable pair
> of free points.

(F2) implies N(T) = 1 + |F_φ| ≤ 1 + |W|. That is (Q) in the complete case, and hence N(T) < N(∅) there. It is
consistent with everything computed so far, and it is the right replacement for (F1).

The blueprint (Ext) of §13.17 needs about log₂(k + 2) jointly absorbable points. In every example found the free
points sit inside one gap of W, and they are absorbable only one at a time. The pair {y, y'} itself must then fire
into T, under a class of small difference that, in these examples, has only endpoint or "between" options. So
(Ext) is not realised.

(F2) is open. A proof must explain why two free points can never be absorbed together, even though, as shown
here, many can be absorbed one at a time.

### 13.21 (F2) is false at k = 137; absorbable pairs, thresholds, and what survives  [proof + computation]

> (Q-dense) below is refuted in §13.22: dense sets can carry 13 jointly absorbable points (k = 7639).

This section settles (F2) negatively. It also shows that compatible free points (counterexamples to (F1)) occur
far below k = 359, and it records the exact and heuristic thresholds for jointly absorbable sets.

Throughout, X ⊆ W is *jointly absorbable* (for φ) if every pair inside S = T ∪ X fires into T. Subsets of an
absorbable set are absorbable, so N(T) ≥ 2^{|X|} for any absorbable X.

**Lemma 13.46 (covering form)** [proof]. Put A = W ∖ X. Then X is jointly absorbable for some complete φ closing T
if and only if, for every class d, there is a c with

  W ⊆ (A + c) ∪ (A + c − d).

*Proof.* By per-class decoupling (Lemma 13.37) φ can be chosen class by class. With φ(d) = c, the d-pair firing
w is {w − c, w − c + d}. No pair inside S fires w ∈ W exactly when, for every w ∈ W, w − c ∉ S or w − c + d ∉ S,
that is, w ∈ (A + c) ∪ (A + c − d). (A = ℤ_k ∖ S. The pairs inside T are included, so closure is part of the
statement.) ∎

So T ∪ X is absorbed exactly when, in every direction d, W is covered by a translate of A ∪ (A − d), where
|W| = |A| + |X|. The case X = {y} is Lemma 13.38.

**Lemma 13.47 (pair class)** [proof]. If X = {y, y + e} is jointly absorbed by φ, then φ(e) ∉ {0, e}, and
y + φ(e) ∈ T. That is, the class e needs a third-party option.

*Proof.* The pair {y, y + e} lies in S and fires y + φ(e), which must lie in T. The endpoint options give y and
y + e, both in X. ∎

This is exactly the difference between compatible (Lemma 13.37(c), where the pair {y₁, y₂} is not involved) and
jointly absorbable. In every near-miss found by the searches below (k = 51 to 127), the pair class was the only
failing class, and K_T(e) = {0, e} there.

**Lemma 13.48 (budget for absorbable pairs)** [proof]. Let φ absorb X = {y₁, y₂}, e = y₂ − y₁, and let b_φ be the
number of classes with φ(d) ∉ {0, d}. Then the number of e-runs of W ∖ X is at most b_φ − (m − H) − 1.
For prime k and n ≥ 3 this gives b_φ ≥ m − H + 2.

*Proof.* Put D_i = (S − y_i) ∖ {0}.
1. If φ(d) = 0 then d ∉ D_i, since otherwise {y_i, y_i + d} fires y_i. If φ(d) = d then −d ∉ D_i, since otherwise
   {y_i − d, y_i} fires y_i.
2. So D₁ ∪ D₂ meets each class with φ(d) ∈ {0, d} in at most one element. Hence |D₁ ∪ D₂| ≤ H + b_φ.
3. (S − y₁) ∩ (S − y₂) = (S ∩ (S − e)) − y₁. With A = W ∖ X and r = |A ∩ (A − e)| this has
   k − 2|A| + r elements. So |D₁ ∪ D₂| = 2|S| − (k − 2|A| + r) − 1 = k − r − 1.
4. Hence r ≥ H − b_φ, and the number of e-runs of A is |A| − r ≤ (n − 2) − H + b_φ = b_φ − (m − H) − 1. ∎

Since ±e both lie in D₁ ∪ D₂, step 2 re-proves Lemma 13.47.

**Counterexample 13.49 to (F2)** [proof by verified example]. Take k = 137 (prime) and

  T = [3, 63) ∪ {100, 105, 110, …, 135} ∪ {136},  |T| = 60 + 8 + 1 = 69 > 137/2,  X = {0, 131}.

Define φ by:
- φ(1) = φ(2) = 0;
- φ(3) = 3 and φ(4) = 4;
- φ(d) = 5 for 5 ≤ d ≤ 37, a third-party offset;
- φ(d) = d for 38 ≤ d ≤ 68.

Then T is closed, and every pair inside T ∪ {0, 131} fires into T. So X is jointly absorbable, and (F2) is
**false**.

The mechanism:
- The comb C = {100, …, 135} is a +5 chain whose top 135 + 5 = 140 ≡ 3 lands on the start of the long run
  I = [3, 63).
- For 5 ≤ d ≤ 37, a pair {a, a + d} inside S has a + 5 ∈ T:
  - for a ∈ I with a + d ∈ T, a ≤ 57, because [63, 100) is a gap of length 37;
  - for a in the comb, or a = 131, a + 5 is the next tooth, or 136;
  - for a = 0, 0 + 5 = 5 ∈ I.
- The pair class is e = 131 − 137 = −6, class 6. It fires 131 + 5 = 136 ∈ T, as Lemma 13.47 requires.

Verification:
- `computations/verify_absorb.py` builds φ class by class and then enumerates every ordered pair of S directly;
  0 pairs fire outside T;
- `comb_family.cpp` (bitsets) and `maxN.cpp` agree;
- `maxN.cpp` gives the freeable set {0, 131, 132} and max N(T) = 5 over all φ (family {∅, {0}, {131}, {0, 131},
  {132}}).

**The family behind it** (`comb_family.cpp`). Put

  T = [3, 3 + L) ∪ {k − 2 − 5i : 0 ≤ i < j} ∪ {k − 1},  X = {0, k − 6}.

The table gives, for each k, the largest |T| = m with X absorbable, over all j and L.

| k | 61–75 | 77–95 | 97–115 | 117–135 | 137–155 | 157–175 | 177–195 | 197 |
|---|---|---|---|---|---|---|---|---|
| teeth j | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| k − 2m | 7 | 5 | 3 | 1 | **−1** | **−3** | **−5** | **−7** |

Every odd k from 61 to 197 was computed. The optimum is always j = ⌊(k + 23)/20⌋ and L = (k − 17)/2, so
m = (k − 15)/2 + ⌊(k + 23)/20⌋. The next theorem proves that this choice works for every odd k. So |T| − k/2
grows like k/20.

**Theorem 13.50 (comb family)** [proof]. Let k be odd, and j an integer with 2 ≤ j and 20j ≤ k + 23. Put
L = (k − 17)/2, g = 5j − 3 and H = (k − 1)/2. Define
- I = [3, 3 + L), whose top element is (k − 13)/2;
- N = {−1, −6} ∪ {−2 − 5i : 0 ≤ i < j} ⊆ [−g, −1];
- T = I ∪ (N ∖ {−6});
- X = {0, −6}.

Let φ(1) = φ(2) = 0, φ(3) = 3, φ(4) = 4, φ(d) = 5 for 5 ≤ d ≤ g, and φ(d) = d for g < d ≤ H. Then every pair of
S = T ∪ X fires into T. Hence |T| = (k − 15)/2 + j, which exceeds k/2 as soon as j ≥ 8. In particular
**(F2) fails for every odd k ≥ 137** (take j = 8).

*Proof.* Put G = c₀ − (k − 11)/2, the length of the gap between the top of I and the bottom tooth c₀ = −g.
Then G = (k + 17)/2 − 5j, and the hypothesis 20j ≤ k + 23 is exactly G ≥ g. Also g ≤ H, and I, N are disjoint.
Write each pair as {a, b} with b = a + d, 1 ≤ d ≤ H; it fires a + φ(d).
- (A) a, b ∈ {0} ∪ I. Then d = b − a ≤ (k − 13)/2 < H.
  - d ≤ 2: fires a. If a = 0 then b ∈ {1, 2} ∉ S, so a ∈ I.
  - d ∈ {3, 4} or d > g: fires b ∈ I.
  - 5 ≤ d ≤ g: fires a + 5 ∈ [5, b] ⊆ I.
- (B) a, b ∈ N. Then d ≤ g − 1.
  - d ≤ 2: fires a. The only such pairs are (−7, −6) and (−2, −1), since −6 + 1, −6 + 2 ∉ S.
  - d ∈ {3, 4}: fires b. Here b ≠ −6, because −9, −10 ∉ S.
  - 5 ≤ d ≤ g: fires a + 5. For a = −2 − 5i, i ≥ 1, this is the next tooth. For a = −6 it is −1. (a = −2 or −1
    has no b ∈ N with d ≥ 5.)
- (C) a ∈ N, b ∈ {0} ∪ I, d = b − a.
  - d ≤ 2: the pairs are (−1, 0) and (−2, 0), firing −1 and −2.
  - d ∈ {3, 4}: fires b. Here b ≠ 0, since −3, −4 ∉ S.
  - 5 ≤ d ≤ g: fires a + 5. This is the next tooth, or 3 (from −2), 4 (from −1), or −1 (from −6).
  - d > g: fires b. Here b ≠ 0, since −d < −g and N ⊆ [−g, −1].
- (D) a ∈ {0} ∪ I, b ∈ N, going forward through the gap. Then d = k − (a − b) ≥ k − (k − 13)/2 − g = G + 1 > g,
  so the pair fires b.
  - b = −6 would need a ≥ k − 6 − H = (k − 11)/2, which exceeds the top of I. So b ∈ T.

Every pair falls in one of (A)–(D), with X = {0, −6} covered in (A), (C) and (D). ∎

For k = 137 and j = 8 this is Counterexample 13.49. The theorem explains the computed table: the two constraints
are L ≤ H − 8 (case (D) for b = −6) and G ≥ g. Maximising L + j under these gives exactly the optimum found
by `comb_family.cpp`., and jointly absorbable pairs are not confined to a neighbourhood of k/2.
For k = 157 and 197 (j = 9, 11), `maxN.cpp` again gives freeable set {0, k − 6, k − 5} and max N(T) = 5.

**Thresholds** (largest |T| admitting a jointly absorbable pair, over all T).

| k | 13 | 17 | 19 | 21 | 23 | 25 | 27 | 29 | 31 |
|---|---|---|---|---|---|---|---|---|---|
| pairs | 3 | 4 | 5 | 8 | 7 | 8 | 10 | 10 | 11 |
| triples | – | – | – | – | 3 | 4 | 5 | 6 | 7 |

- These are exhaustive over all T up to rotation (`absorb_dens.cpp`).
- `abs_indep.cpp` is an independent brute force: no rotation reduction, every c tested against every pair. It
  agrees on the counts at k = 13, 17, 19 and 23, both at the threshold and one above. For example, at k = 23 it
  finds 616 = 88 · 7 sets with 0 ∈ T at |T| = 7, and 0 at |T| = 8.
- For prime k ≥ 17 the pair threshold is (k − 9)/2, and the triple threshold is (k − 17)/2 for 23 ≤ k ≤ 31.
- Composite k can exceed this through subgroups (k = 21, 27).

Above the exhaustive range, annealing with the pair fixed at {0, 1} (`anneal_pair.cpp`; WLOG for prime k by
translation and dilation) gives lower bounds. These are heuristic, but the annealer reproduces the exact values at
k = 31.
- (k − 9)/2 at k = 37, 41, 43, 47 and 53. At k = 37–47, three annealing seeds at (k − 7)/2 found nothing.
- (k − 7)/2 at k = 59 and 67. The k = 67 instance is T = [3, 28) ∪ {50, 55, 60, 65, 66}, X = {0, 61} in dilated
  coordinates. It is the j = 4 member of the family above, which gives (k − 7)/2 for every odd k from 61 to 75.

For an interval T = [0, m), the threshold is only ⌊(k − 3)/4⌋, verified for 13 ≤ k ≤ 61 (`interval_abs.cpp`).
The structure that pushes absorbability past k/2 is a long run plus a short arithmetic comb.

**Compatible free points occur much earlier than k = 359.** Annealing (`anneal_abs.cpp`) found two jointly free
points with |T| = (k + 1)/2:
- k = 51 (composite): T = {0,3,4,8,9,12,13,16,17,18,20,21,25,27,29,30,33,34,37,38,39,42,46,47,48,50}, with free
  points 5 and 26;
- k = 61 (prime): T = {1,4,5,6,7,9,13,17,18,19,21,25,26,29,30,33,34,37,38,41,42,43,45,46,49,50,53,54,55,57,58},
  with free points 2 and 14.

In direction 12 the k = 61 set T has four runs, and its free points are adjacent there. Both were checked by
`phi_out.py` (explicit φ, direct pair enumeration), `verify_pair.cpp` and `maxN.cpp` (max N(T) = 3 in both).
Further instances with |T| = (k + 1)/2 occur at k = 81, 83, 101 and 127. These were checked with one program
only, `analyze_pair.py`.

So the smallest k carrying a counterexample to (F1) lies between 35 and 51. The smallest prime one lies between
37 and 61.

**What survives.**
- In every configuration examined, max N(T) is tiny:
  - 3 at k = 51 and 61;
  - 5 on the family at k = 137, 157 and 197.
- (Q) (N(T) ≤ |W| + 1) and the counting lemma N(T) < N(∅) = k + 1 are untouched.
- The blueprint (Ext) needs an absorbable set X with 2^{|X|} ≳ k. No absorbable triple with |T| > k/2 is known.

The triple thresholds (k − 17)/2 behave like the pair thresholds (k − 9)/2 did at small k. The pair thresholds
crossed k/2 only at k = 137, through a structure invisible to exhaustive search. So the absence of triples is
**not** evidence that they cannot occur at larger k.

**Corrected targets.**
- **(F2) is false.** The dense-end statement that remains plausible is quantitative:
  > **(Q-dense)** In a complete translation-invariant system, a closed T with |T| > k/2 has N(T) ≤ |W| + 1.
- It suffices for the counting lemma at the dense end. It would follow from (F2), which is now refuted, so it
  needs a new mechanism.
- The search side should look for absorbable triples, and larger absorbable sets, in comb-type structures with
  several offsets. Such a set with 2^{|X|} ≥ k + 1 would realise (Ext) at the dense end.

### 13.22 (Ext) is realised: the quantitative lemma of §13.17 is false; (TF) is not  [proof by verified example + computation]

This section answers the question left at the end of §13.21. Dense closed sets *can* carry many jointly
absorbable points, enough to beat N(∅). But in the same design, sparser sets carry even more. So the counterexample
refutes the *sufficient condition* of Reduction 13.32, and not (TF).

**Exact thresholds by SAT** (`abs_sat.py`). The SAT formula has:
- Boolean variables for T, X and the whole rule φ (p[d][c] for every class d and option c);
- one clause per (a, d, c): ¬s_a ∨ ¬s_{a+d} ∨ ¬p[d][c] ∨ t_{a+c};
- cardinality constraints on |T| and |X|;
- X ⊇ {0, 1}, which is WLOG for prime k.

It reproduces the exhaustive thresholds of §13.21 at k = 23, 29 and 31 (SAT at the threshold, UNSAT one above).
New exact values, where UNSAT is a proof of non-existence:

| k | 37 | 41 | 43 | 47 |
|---|---|---|---|---|
| largest \|T\| with an absorbable pair | 14 | 16 | 17 | 19 |
| largest \|T\| with an absorbable triple | 8 | 11 | 11 | – |

So the pair threshold is exactly (k − 9)/2 for prime 17 ≤ k ≤ 47. From k = 59 the comb family of Theorem 13.50
goes beyond it.

**Fixed-rule SAT** (`fixphi_sat.py`). Fix φ to a piecewise template:

  φ = 0 on [1, a₁], φ(d) = d on [a₁+1, s−1], φ = s on [s, g], φ(d) = d on (g, H].

The SAT problem in T and X then has only k·H clauses. Within s ≤ 6 it recovers Theorem 13.50 as the only template
at k = 137, and with s ≤ 12 it finds no absorbable triple with |T| > k/2 at k = 137. With |T| = (k + 1)/2 it finds
absorbable **triples** at:
- k = 401 (a₁ = 4, s = 9, g = 94–96);
- k = 451 and k = 501 (a₁ = 3, s = 7, g = 115–117).

All were re-verified by direct enumeration. At k = 451 the set is (signed residues)

  T = [4, 209] ∪ {−3, −10, −17, …, −115} ∪ {−2, −9} ∪ {−1},  X = {0, −8, −16}.

**How it works** [analysis]. Under such a template, a point x ∈ X needs the following:
- no point of S in x + [1, a₁] or in x − [a₁+1, s−1];
- no point of S in x − (g, H]: a window that must fall in the long gap after I;
- x + s ∈ T.

Near 0 the T-points of the negative region form upward s-chains, {b, b+s, …, top}, whose tops lie in [−a₁, −1].
So there are at most a₁ chains, one per residue −1, …, −a₁. A point of X ∖ {0} sits exactly s below the bottom of
a chain, so |X| ≤ a₁ + 1.

The chains that host a point of X must be short and staggered. The window forces the top of I down to
x_min + H. The other chains are long, and they supply the density needed for |T| > k/2.

**The staircase** (`staircase.cpp`, `staircase_check.py`). Given r, a₁ ≥ r, s = 2a₁ + 1 and g, put
top = H − (r−1)(s+1), and:
- I = [a₁+1, top];
- hosting chains, for 1 ≤ i ≤ r − 1: {−i − ts : 0 ≤ t < i};
- long chains, for r ≤ ρ ≤ a₁: {−ρ − ts : t ≥ 0, −ρ − ts ≥ −g};
- T = I ∪ chains, and X = {0} ∪ {−i(s+1) : 1 ≤ i ≤ r − 1}.

Smallest odd k with |T| > k/2 for which every pair of T ∪ X fires into T under the template φ (all pairs
enumerated):

| r | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | **13** | 14 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| k | 133 | 325 | 645 | 1017 | 1541 | 2093 | 2821 | 3553 | 4485 | 5397 | 6505 | **7625** | 8937 |
| a₁ | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 25 | 25 | 29 |

So k ≈ 44 r². The pair case k = 133 is even smaller than Theorem 13.50's 137.

**Counterexample 13.51 to the quantitative lemma** [proof by verified example, two independent programs]. Take
k = 7639 (prime), r = 13, a₁ = 25, s = 51, g = 2221. Then:
- the staircase T is closed, with |T| = 3820 > k/2;
- its 13 points X = {0, −52, −104, …, −624} are jointly absorbable. Every subset of X can be added, so
  N(T) ≥ 2¹³ = 8192;
- the rule graph is complete, so N(∅) = k + 1 = 7640;
- T has exactly 13 free points under this φ (`staircase_check.py --free`), so N(T) = 8192 exactly.

Hence **N(T) > N(∅) for a closed T with |T| > k/2**. Checks:
- `staircase.cpp` enumerates every ordered pair of S;
- `staircase_check.py` (pure Python, written separately) checks class by class, and recomputes the free points;
- negative control: g = 2300 gives 1,560 failing pairs.

The same holds at k = 7625 (composite) and k = 8937 (r = 14).

Consequently these are all **false**:
- the quantitative lemma of §13.17, "closed T with |T| ≥ k/2 ⇒ N(T) < N(∅)", in 𝒯_k (k = 7639). So the
  hypothesis of Reduction 13.32 fails, and that route to C in 𝒯_k is closed;
- (Q) for |T| > k/2, and (Q-dense) of §13.21: N(T) = 8192 > |W| + 1 = 3820;
- (P) in the complete case.

The blueprint (Ext) of §13.17 is realised.

**But this design does not violate (TF).**
- With the *same* φ (a₁ = 25, s = 51, g = 2221), the staircase with r = 26 (no long chain) is a closed Z with
  |Z| = 2819 < k/2. It has 26 jointly absorbable points (verified the same way), so N(Z) ≥ 2²⁶ > 8192 = N(T).
- So T is not a top member. The top level of this design contains sparse sets. Its first level sum Λ(v₁) is
  negative unless some dense closed set reaches N_max ≥ 2²⁶.
- The mechanism points the same way. Shortening I relaxes the window and makes room for more hosting chains, so
  in this construction sparser sets absorb more.

The question asked by §13.17 ("can a base larger than half carry the star?") has answer **yes**. But the
star is not on top. (Ext) was a necessary step towards a (TF) violation, not a sufficient one: §13.17 already
required that the translates of T be the whole top family.

**The corrected target for C in 𝒯_k.** Comparison with N(∅) is too weak. What is needed is comparison with
the *best sparse set*:

> **(Dom)** For every single-target rule system on ℤ_k and every closed T with |T| ≥ k/2, there is a closed Z
> with |Z| < k/2 and N(Z) > N(T).

(Dom) implies that every top member is sparse, hence Λ(v₁) < 0, hence (TF_tr) in 𝒯_k by Lemma 13.26. It holds in
every example of §§13.20–13.22:
- the comb family, where N(T) = 5 < N(∅);
- the staircase, where 2¹³ < 2²⁶.

It is open. A natural attack is to build Z from T by a *shrinking map*: cut the long run I, and re-host its
chains, so that the number of absorbable points goes up.
