# Weak selections for closed discrete sets that cannot be extended

## 1. Statement

All spaces are Hausdorff. For a space X let F_2(X) be the family of all subsets of X with one or two
points, with the Vietoris topology. A *weak selection* for X is a map f : F_2(X) → X with f(S) ∈ S for
every S ∈ F_2(X). A weak selection for a discrete space is always continuous. The space X is *weakly
orderable* if there is a linear order on X whose order topology is contained in the topology of X; then
f(S) = min S is a continuous weak selection for X, because any two points x < y have neighbourhoods O and
O′ such that u < v for all u ∈ O and v ∈ O′. As in the survey quoted below, X is called *totally
disconnected* if every point of X is an intersection of clopen sets.

**Theorem.** There are a separable complete metric space X that is totally disconnected and weakly
orderable, and a countable closed discrete set Z ⊂ X, such that some weak selection for Z cannot be
extended to a continuous weak selection for X.

*The questions.* In V. Gutev's survey *Extension of hyperspace selections* (arXiv:2310.19085v2), 𝓕(X) is
the family of all nonempty closed subsets of X, and the following questions are asked.

* Question 3: "Let X be a totally disconnected strongly cwH space. If X has a continuous weak selection,
  then is it true that for every discrete Z ∈ 𝓕(X), each weak selection for Z can be extended to a
  continuous weak selection for X?"
* Question 5: "Let X be a totally disconnected normal [space] which has a continuous weak selection. Then,
  is it true that for every countable discrete Z ∈ 𝓕(X), each weak selection for Z can be extended to a
  continuous weak selection for X?"
* Question 6: "Let X be a totally disconnected collectionwise normal space with a continuous weak
  selection. Then, is it true that for every discrete Z ∈ 𝓕(X), each weak selection for Z can be extended
  to a continuous weak selection for X? What about if X is paracompact or even metrizable?"

Here cwH stands for collectionwise Hausdorff: every closed discrete set Z has a pairwise disjoint family
of open sets U_z ∋ z, z ∈ Z; for *strongly* cwH spaces the family can be chosen to be discrete. Metrizable
spaces are paracompact, collectionwise normal and strongly cwH. So the theorem answers all three questions
in the negative.

*What was known.* By Corollary 3.5 of the survey the answer to Question 3 is "yes" for zero-dimensional
spaces, that is, for spaces with a base of clopen sets. By Corollary 3.2 finite sets Z cause no difficulty
in a totally disconnected space. By Theorem 3.4, if all weak selections for all countable closed discrete
sets can be extended, then every countable closed discrete set Z has a pairwise disjoint family of clopen
sets U_z ∋ z. In our space there is a point z of Z that cannot be separated from the rest of Z by a clopen
set. So the theorem could also be deduced from Theorem 3.4. We give a direct argument (Lemma 1), which
uses only four points of Z at a time.

ℕ = {0, 1, 2, …}.

## 2. The obstruction

**Lemma 1.** Let Z be a closed discrete subset of a space X, and let z, a, b be three different points of
Z. Suppose that every clopen set W ⊂ X with z ∈ W contains a point of Z ∖ {z, a, b}. Then some weak
selection for Z cannot be extended to a continuous weak selection for X.

*Proof.* Let η be a weak selection for Z with

η({z, a}) = z, η({a, b}) = a, η({z, b}) = b, and η({c, b}) = c for all c ∈ Z ∖ {z, a, b}.

Suppose that f is a continuous weak selection for X that extends η. For x ≠ y we write x < y if f({x, y})
= x. This relation need not be transitive. The sets {x : x < y} and {x : y < x} are open for every y ∈ X.
To see this, let x ≠ y, and let O and O′ be disjoint open sets with x ∈ O and y ∈ O′. The map x′ ↦ {x′, y}
is continuous with respect to the Vietoris topology, and f is continuous. So if x < y, then x′ ∈ O and
f({x′, y}) ∈ O for all x′ close to x, hence x′ < y. If y < x, then x′ ∈ O and f({x′, y}) ∈ O′ for all x′
close to x, hence y < x′.

Let W = {x : b < x and x < a}, a set that contains neither a nor b. Then W is open. Its complement is {x :
x < b} ∪ {x : a < x}. Indeed, a point x different from a and b that is not in W satisfies x < b or a < x;
the point a lies in the first set, and b in the second set, because a < b; and clearly both sets are
disjoint from W. So W is clopen. We have z ∈ W, because b < z and z < a. By assumption there is a point c
∈ W ∩ Z different from z, a, b. But c < b, so c ∉ W, a contradiction. ∎

## 3. The space of summable sets

For A ⊂ ℕ let |A| = Σ_{n ∈ A} 1/(n + 1) ∈ [0, ∞]. Let E be the set of all A ⊂ ℕ with |A| < ∞, with the
metric d(A, B) = |A △ B|, where △ is the symmetric difference. If A is identified with the sequence whose
n-th term is 1/(n + 1) for n ∈ A and 0 for n ∉ A, then E is a subset of the Banach space ℓ¹, |A| is the
norm of A, and d is the metric of ℓ¹. This subset is closed, because it is given by conditions on the
single coordinates: the n-th one is 0 or 1/(n + 1). So E is complete. The finite sets are dense in E, so E
is separable.

(1) If d(A, B) < 1/(k + 1), then k ∈ A if and only if k ∈ B. So {A ∈ E : k ∈ A} is a clopen set.

This space is known as the *harmonic Erdős space*, see Remark 1. The idea of the following
lemma goes back to P. Erdős (1940); compare Lemma 4.2 in [DM], a lemma of the same kind for a class of such
spaces. We do not use that lemma; the proof below is complete.

**Lemma 2.** Let U ⊂ E be a clopen set that is bounded, that is, |A| ≤ R for some number R and all A ∈ U.
Then ∅ ∉ U.

*Proof.* Suppose that ∅ ∈ U. We add the numbers 0, 1, 2, … one after the other as long as this does not
lead out of U: let A_0 = ∅, let A_{n+1} = A_n ∪ {n} if this set lies in U, and A_{n+1} = A_n otherwise.
Then A_n ∈ U, A_n ⊂ {0, …, n − 1}, and d(A_n, A_{n+1}) = |A_{n+1}| − |A_n|. Since |A_n| ≤ R for all n, the
sum of these distances is at most R. So (A_n) is a Cauchy sequence, and it converges to a set A ∈ E. Since
U is closed, A ∈ U. Since U is open, there is ε > 0 such that U contains all B ∈ E with d(B, A) < ε. For
all large n we have d(A_n, A) < ε/2 and 1/(n + 1) < ε/2. So d(A_n ∪ {n}, A) < ε, hence A_n ∪ {n} ∈ U and
A_{n+1} = A_n ∪ {n}. If this holds for all n ≥ N, then |A_{N+k}| = |A_N| + Σ_{j<k} 1/(N + j + 1) for all
k. The harmonic series diverges, so these numbers are not bounded by R, a contradiction. ∎

## 4. The space X

The space X consists of countably many copies of E and one more point z:

X = (ℕ × E) ∪ {z}.

For p = (n, A) ∈ ℕ × E let h(p) = max{1/(n + 1), 1/(1 + |A|)}. On ℕ × E we have the metric D((n, A), (m,
B)) = max{|n − m|, d(A, B)}. Then

(2) |h(p) − h(q)| ≤ D(p, q),

where p = (n, A) and q = (m, B). Indeed, |max{s, t} − max{s′, t′}| ≤ max{|s − s′|, |t − t′|} for all real
numbers. If n ≠ m, then |1/(n + 1) − 1/(m + 1)| < 1 ≤ |n − m|. And |1/(1 + |A|) − 1/(1 + |B|)| ≤ ||A| −
|B|| ≤ d(A, B). The metric of X is defined by

ρ(p, z) = h(p) and ρ(p, q) = min{D(p, q), h(p) + h(q)} for p, q ∈ ℕ × E.

*ρ is a metric.* We check the triangle inequality; the rest is clear, since h > 0. The inequality ρ(p, q)
≤ ρ(p, z) + ρ(z, q) holds by definition. By (2) and since h > 0 we have |h(p) − h(q)| ≤ ρ(p, q), which is
the triangle inequality for p, q, z in the two other orders. Now let p, q, r ∈ ℕ × E. If ρ(p, q) = D(p, q)
and ρ(q, r) = D(q, r), then ρ(p, r) ≤ D(p, r) ≤ ρ(p, q) + ρ(q, r). If ρ(p, q) = h(p) + h(q), then ρ(p, r)
≤ h(p) + h(r) ≤ h(p) + h(q) + ρ(q, r). The case ρ(q, r) = h(q) + h(r) is the same.

*X is complete.* Let (p_k) be a Cauchy sequence. The numbers ρ(p_k, z) form a Cauchy sequence too, with a
limit l ≥ 0. If l = 0, then p_k → z. If l > 0, then for all large k we have p_k ≠ z and h(p_k) > l/2. If
ρ(p_k, p_m) < l for two such points, then ρ(p_k, p_m) = D(p_k, p_m). So the sequence is a Cauchy sequence
in ℕ × E, from some index on. This space is complete, and ρ ≤ D. So the sequence converges in X.

*X is separable,* because the points (n, A) with finite sets A are dense in ℕ × E, and ρ ≤ D. Together
with z they form a countable dense set.

(3) Let 0 < δ ≤ h(p). If ρ(q, p) < δ, then q ∈ ℕ × E and D(q, p) < δ. For ρ(z, p) = h(p) ≥ δ, and h(q) +
h(p) > δ for q ∈ ℕ × E.

*Clopen sets.* For n, k ∈ ℕ let X_n = {n} × E and X_{n,k} = {(n, A) : k ∈ A}. These sets are clopen in X.
If p = (m, A), then by (3) and (1) all points q close enough to p have the form (m, B), with k ∈ B if and
only if k ∈ A. So p has a neighbourhood that is contained in X_n or disjoint from it, and the same holds
for X_{n,k}. The point z has the distance h(p) ≥ 1/(n + 1) from every point p ∈ X_n, and X_{n,k} ⊂ X_n.
Any two different points of X are separated by one of the countably many sets X_n and X_{n,k}: a point (n,
A) is separated from z and from all (m, B) with m ≠ n by X_n, and from (n, B) with B ≠ A by X_{n,k} for
any k ∈ A △ B. So X is totally disconnected.

*X is weakly orderable.* Let C_0, C_1, … be a list of the sets X_n and X_{n,k}. The map x ↦ Σ {3^(−i) : x
∈ C_i} from X to ℝ is continuous, because it is the sum of a uniformly convergent series of continuous
functions, and it is injective: if i is the first index such that exactly one of two points lies in C_i,
then the i-th terms differ by 3^(−i), and all later terms together make a difference of at most Σ_{j>i}
3^(−j) = 3^(−i)/2. So the order of ℝ gives a linear order on X whose open intervals and rays are open in
X.

**Lemma 3.** If W ⊂ X is clopen and z ∈ W, then (n, ∅) ∈ W for all but finitely many n.

*Proof.* Let ε > 0 be such that W contains all points p with ρ(p, z) < ε, and let n be so large that ε >
1/(n + 1). Let U = {A ∈ E : (n, A) ∉ W}. The map A ↦ (n, A) is continuous, so U is clopen in E. If A ∈ U,
then h((n, A)) ≥ ε, hence 1/(1 + |A|) ≥ ε and |A| ≤ 1/ε. So U is bounded, and ∅ ∉ U by Lemma 2. This means
(n, ∅) ∈ W. ∎

## 5. Proof of the theorem

Let Z = {z} ∪ {(n, ∅) : n ∈ ℕ}. Since h((n, ∅)) = 1, any two different points of Z have a distance of at
least 1. So Z is closed and discrete. By Lemma 3, every clopen set that contains z contains infinitely
many points of Z. So Lemma 1 can be applied with a = (0, ∅) and b = (1, ∅), and the theorem is proved. ∎

## 6. Remarks

These remarks are not used above and are not part of the Lean proof (the file DiscreteSets.lean).

*Remark 1.* E is homeomorphic to complete Erdős space, the closed subspace of ℓ² that consists of all
vectors whose coordinates lie in {0} ∪ {1/n : n ≥ 1}. This is due to J. J. Dijkstra (*A criterion for
Erdős spaces*, Proc. Edinb. Math. Soc. 48 (2005)); see [DM], Example 4.18. In [DM], Lemma 4.2, it is shown
for a large class of such spaces that all nonempty clopen subsets are unbounded.

*Remark 2.* X is not zero-dimensional, by Corollary 3.5 of the survey, or directly by Lemma 3: no clopen
neighbourhood of z is disjoint from Z ∖ {z}. One copy of E together with a point at infinity would not be
enough, because this space is connected. For complete Erdős space this is due to A. Lelek (1961), see
[DM], Section 2. For E it follows from the proof of Lemma 2: if one starts with any set A_0 ∈ U and adds
only numbers that do not belong to A_0, the same argument shows that no nonempty clopen subset of E is
bounded.

[DM] J. J. Dijkstra and J. van Mill, *Characterizing complete Erdős space*, Canad. J. Math. 61 (2009),
124–140.
