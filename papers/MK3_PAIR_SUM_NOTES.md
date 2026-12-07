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
