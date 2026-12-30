# Weak selections for closed discrete sets that cannot be extended

For a Hausdorff space X let F₂(X) be the family of its subsets with one or two points, with the Vietoris
topology. A *weak selection* for X is a map f : F₂(X) → X with f(S) ∈ S for every S. If Z is a closed
discrete subset of X, then every weak selection for Z is continuous, and one can ask whether it extends to
a continuous weak selection for X. V. Gutev's survey *Extension of hyperspace selections*
(arXiv:2310.19085v2) proves that it does if X has a base of clopen sets, a continuous weak selection, and
enough separation (Corollary 3.5). It asks whether the same is true if X is only *totally disconnected*,
that is, if every point is an intersection of clopen sets.

**Theorem.** There are a separable complete metric space X that is totally disconnected and weakly
orderable, and a countable closed discrete set Z ⊂ X, such that some weak selection for Z cannot be
extended to a continuous weak selection for X.

This answers Questions 3, 5 and 6 of the survey in the negative:

| Question | Totally disconnected space X with a continuous weak selection; X is also |
|---|---|
| 3 | strongly collectionwise Hausdorff |
| 5 | normal, and the set Z is countable |
| 6 | collectionwise normal; "what about if X is paracompact or even metrizable?" |

We found no earlier answer.

* [PROOF.md](PROOF.md): the complete proof, about two pages.
* [DiscreteSets.lean](DiscreteSets.lean): the same proof in Lean 4 with Mathlib. The theorem is
  `exists_space`; the consequences are `question_3`, `question_5` and `question_6`.

## The idea in a few words

A continuous weak selection on X defines a relation "x is chosen from {x, y}". If z, a, b are three points
with z before a, a before b and b before z, then the points between b and a form a clopen set that
contains z. So a weak selection for Z that puts other points of Z outside this clopen set can be extended
only if some clopen set separates z from those points.

The space X is built such that no clopen set does this. It consists of countably many copies of Erdős's
one-dimensional totally disconnected space, here in the form of the sets A ⊂ ℕ with Σ 1/(n + 1) < ∞, and
of one more point z. Only the large sets A in the late copies are close to z. A clopen set that contains
the large sets A of one copy contains the whole copy, by the classical argument of Erdős. So every clopen
set that contains z contains the empty sets of almost all copies, although these points have a distance of
1 from z.

## What is proved, assumed and unchecked

| | |
|---|---|
| Proved | The theorem and the three consequences. All of it is formalised, without `sorry` and without `native_decide`. |
| Assumed | Only the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`. |
| Checked by program | Lean 4.36.0; Lean's kernel again on the compiled file (`leanchecker-paranoid`); [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel written in Rust. |
| Not formalised | That metrizable spaces are collectionwise normal and paracompact (well known), and the remarks at the end of PROOF.md. |
| Not checked | No mathematician has reviewed the text yet. That we found no earlier answer does not prove that there is none. |

## How to check it

With [elan](https://github.com/leanprover/elan) and git installed:

```
./check/run.sh                  # downloads the compiled Mathlib (about 7 GB), then runs all three checks
python3 check/definitions.py    # compares the copied definitions with those of Formal Conjectures
```

The checks take a few minutes after the download. [check/results.txt](check/results.txt) is the output of
our run. The definitions of a selection and of F_n(X) are copied unchanged from [Formal
Conjectures](https://github.com/google-deepmind/formal-conjectures) (`Chapter17.lean`). The definitions of
a weakly orderable space (`WeaklyOrderable`), of the extension property (`WeakSelectionsExtend`) and of a
strongly collectionwise Hausdorff space are ours; they stand at the top of the Lean file. "Totally
disconnected" in the sense of the survey is `TotallySeparatedSpace` in Mathlib.

## What is not ours

**The questions** are from Gutev's survey.

**The copies of Erdős space.** The space of the sets A ⊂ ℕ with Σ 1/(n + 1) < ∞ is known as the harmonic
Erdős space. It is homeomorphic to complete Erdős space (J. J. Dijkstra 2005). That its nonempty clopen
subsets are unbounded goes back to P. Erdős (1940); for the space see Example 4.18, and
compare Lemma 4.2, in the paper of
Dijkstra and van Mill named below.

**Circular triples.** The use of three points that are chosen from each other in a circle, in order to
obtain clopen sets, is in Gutev's proof of Theorem 3.4 of the survey, which refers to earlier work of his.
The theorem above could also be deduced from that Theorem 3.4.

**What we add:** the space X.

## Sources, and how we know them

"Read" means that the passages named here were read in the source itself.

| Source | Used for | How |
|---|---|---|
| V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2 (2024); Questions Answers Gen. Topology 43 (2025) | the questions and what was known | the arXiv version read, the journal version not |
| J. J. Dijkstra and J. van Mill, *Characterizing complete Erdős space*, Canad. J. Math. 61 (2009) | the harmonic Erdős space, Lemma 4.2, Example 4.18 | these passages read |
| J. J. Dijkstra, *A criterion for Erdős spaces*, Proc. Edinb. Math. Soc. 48 (2005); P. Erdős, *The dimension of the rational points in Hilbert space*, Ann. of Math. 41 (1940); A. Lelek, *On plane dendroids and their end points in the classical sense*, Fund. Math. 49 (1961) | the same | quoted from the paper of Dijkstra and van Mill |

## How this was made

AI agents (Claude, by Anthropic) found the space and this proof, wrote the Lean file and wrote this text,
on 30 December 2026. Two other AI agents that saw nothing but the statement and the proof searched it for
an error; both found it correct and asked for more detail in some places, which was added. No human
mathematician has taken part yet. Corrections and references to earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
