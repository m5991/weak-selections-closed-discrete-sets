import Mathlib

/-!
# Weak selections for closed discrete sets that cannot be extended

Let `F_2(X)` be the family of the subsets of `X` with one or two points, with the Vietoris topology.
A weak selection for `X` is a map `f : F_2(X) → X` with `f S ∈ S` for every `S`.

Main result, `exists_space`: there are a complete separable metric space `X` and a countable closed
discrete set `Z ⊆ X` such that

* every point of `X` is an intersection of clopen sets (`TotallySeparatedSpace`);
* `X` is weakly orderable, and so it has a continuous weak selection;
* there is a weak selection for `Z` that cannot be extended to a continuous weak selection for `X`.

Consequences: `question_3`, `question_5` and `question_6` answer Questions 3, 5 and 6 in V. Gutev,
*Extension of hyperspace selections*, arXiv:2310.19085v2, in the negative.

The sections follow the written proof (`PROOF.md`). Everything is proved from Mathlib. The last
lines print the axioms used. The section on neighbourhoods in the hyperspace is taken from
https://github.com/m5991/metrizable-not-weakly-orderable (Apache License 2.0).
-/

/-! ## Definitions

The next three definitions are copied unchanged from google-deepmind/formal-conjectures (Apache
License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

open TopologicalSpace Set

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def finiteFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.Nonempty ∧ s.encard ≤ n}

/-- `X` is weakly orderable: there is a linear order whose order topology is contained in the
topology of `X`. -/
def WeaklyOrderable (X : Type*) [t : TopologicalSpace X] : Prop :=
  ∃ _ : LinearOrder X, t ≤ Preorder.topology X

open Topology Filter

/-- Every continuous weak selection for `Z` can be extended to a continuous weak selection
for `X`. -/
def WeakSelectionsExtend {X : Type*} [TopologicalSpace X] (Z : Set X) : Prop :=
  ∀ η, IsSelection {S | S ∈ finiteFamily X 2 ∧ S ⊆ Z} η →
    ∃ f, IsSelection (finiteFamily X 2) f ∧ ∀ S ∈ finiteFamily X 2, S ⊆ Z → f S = η S

/-- `X` is strongly collectionwise Hausdorff: every closed discrete set `Z` has a discrete family of
open sets `U z ∋ z`, `z ∈ Z`. A family is discrete if every point of `X` has a neighbourhood that
meets at most one member of the family. -/
def StronglyCollectionwiseHausdorff (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ Z : Set X, IsClosed Z → DiscreteTopology Z → ∃ U : X → Set X,
    (∀ z ∈ Z, IsOpen (U z) ∧ z ∈ U z) ∧
    ∀ x, ∃ V ∈ 𝓝 x, ∀ z ∈ Z, ∀ z' ∈ Z, (U z ∩ V).Nonempty → (U z' ∩ V).Nonempty → z = z'

/-! ## The proof -/

namespace Discrete

/-! ### Neighbourhoods in the hyperspace, and weak selections from relations -/

section Topology

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

/-- `A` is contained in the union of the sets `V x`, `x ∈ S`, and meets each of them. -/
def Close (V : X → Set X) (S : Finset X) (A : Set X) : Prop :=
  (A ⊆ ⋃ x ∈ S, V x) ∧ ∀ x ∈ S, (A ∩ V x).Nonempty

theorem eventually_close {V : X → Set X} {S : Finset X} (hV : ∀ x, IsOpen (V x))
    (hx : ∀ x ∈ S, x ∈ V x) : ∀ᶠ A in 𝓝 (S : Set X), Close V S A := by
  have h1 : IsOpen (⋃ x ∈ S, V x) := isOpen_biUnion fun x _ => hV x
  have h2 : (S : Set X) ⊆ ⋃ x ∈ S, V x := fun x hxS => mem_iUnion₂.2 ⟨x, hxS, hx x hxS⟩
  have h3 : ∀ᶠ A in 𝓝 (S : Set X), ∀ x ∈ S, (A ∩ V x).Nonempty := by
    rw [Finset.eventually_all]
    intro x hxS
    exact (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hV x)).mem_nhds
      ⟨x, hxS, hx x hxS⟩
  filter_upwards [h1.powerset_vietoris.mem_nhds h2, h3] with A hA hA'
  exact ⟨hA, hA'⟩

theorem exists_close {R : Finset X} {O : Set (Set X)} (hO : O ∈ 𝓝 (R : Set X)) :
    ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x ∈ R, x ∈ W x) ∧ ∀ A, Close W R A → A ∈ O := by
  obtain ⟨O', hO'O, hO', hR⟩ := mem_nhds_iff.1 hO
  obtain ⟨B, hB, hvB, hBO⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.exists_subset_of_mem_open hR hO'
  obtain ⟨u, ⟨hu, huo⟩, rfl⟩ := hB
  obtain ⟨h1, h2⟩ := hvB
  refine ⟨fun x => ⋂ U ∈ {U ∈ u | x ∈ U}, U, fun x => ?_, fun x _ => ?_,
    fun A hA => hO'O (hBO ⟨?_, ?_⟩)⟩
  · exact (hu.subset (Set.sep_subset _ _)).isOpen_biInter fun U hU => huo U hU.1
  · exact mem_iInter₂.2 fun U hU => hU.2
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hA.1 hy)
    obtain ⟨U, hU, hxU⟩ := h1 (Finset.mem_coe.2 hx)
    exact ⟨U, hU, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩
  · intro U hU
    obtain ⟨x, hx, hxU⟩ := h2 U hU
    obtain ⟨y, hy, hyx⟩ := hA.2 x (Finset.mem_coe.1 hx)
    exact ⟨y, hy, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩

/-- A relation that decides every pair of different points and is stable near every such pair gives
a continuous weak selection. -/
theorem hasSelection_two [T2Space X] [Nonempty X] (R : X → X → Prop)
    (htot : ∀ p q, p ≠ q → (R p q ↔ ¬ R q p))
    (hopen : ∀ p q, p ≠ q → R p q → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧
      ∀ p' ∈ U, ∀ q' ∈ V, R p' q') : HasSelection (finiteFamily X 2) := by
  classical
  -- every set in the family is `{a, b}` with `a = b` or `R a b`
  have h1 : ∀ A ∈ finiteFamily X 2, ∃ a b, A = {a, b} ∧ (a = b ∨ R a b) := by
    rintro A ⟨hne, hA⟩
    rcases hA.lt_or_eq with h | h
    · have h3 : A.encard ≤ 1 := by
        have h4 : A.Finite := Set.finite_of_encard_le_coe hA
        rw [h4.encard_eq_coe_toFinset_card] at h ⊢
        norm_cast at h ⊢
        omega
      obtain ⟨a, rfl⟩ := Set.encard_eq_one.1 (h3.antisymm (Set.one_le_encard_iff_nonempty.2 hne))
      exact ⟨a, a, by simp, Or.inl rfl⟩
    · obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.1 (by simpa using h)
      by_cases hR : R a b
      · exact ⟨a, b, rfl, Or.inr hR⟩
      · exact ⟨b, a, Set.pair_comm a b, Or.inr ((htot b a hab.symm).2 hR)⟩
  have h2 : ∀ A : Set X, ∃ a, A ∈ finiteFamily X 2 → ∃ b, A = {a, b} ∧ (a = b ∨ R a b) := by
    intro A
    by_cases hA : A ∈ finiteFamily X 2
    · obtain ⟨a, b, h⟩ := h1 A hA
      exact ⟨a, fun _ => ⟨b, h⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hA⟩
  choose f hf using h2
  have hmem : ∀ A ∈ finiteFamily X 2, f A ∈ A := by
    intro A hA
    obtain ⟨b, hAb, -⟩ := hf A hA
    have h3 : f A ∈ ({f A, b} : Set X) := Set.mem_insert _ _
    rwa [← hAb] at h3
  refine ⟨f, ?_, hmem⟩
  · intro A hA
    obtain ⟨b, hAb, hab⟩ := hf A hA
    set a := f A with ha
    rw [ContinuousWithinAt, tendsto_nhds]
    intro O hO haO
    rw [← ha] at haO
    have key : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ U ⊆ O ∧
        ∀ p ∈ U, ∀ q ∈ V, p = q ∨ (¬ R q p) ∨ a = b := by
      by_cases h : a = b
      · exact ⟨O, O, hO, hO, haO, h ▸ haO, subset_rfl, fun _ _ _ _ => Or.inr (Or.inr h)⟩
      · obtain ⟨U, V, hU, hV, hpU, hqV, h3⟩ := hopen a b h (hab.resolve_left h)
        refine ⟨U ∩ O, V, hU.inter hO, hV, ⟨hpU, haO⟩, hqV, inter_subset_right, ?_⟩
        intro p hp q hq
        by_cases hpq : p = q
        · exact Or.inl hpq
        · exact Or.inr (Or.inl ((htot p q hpq).1 (h3 p hp.1 q hq)))
    obtain ⟨U, V, hU, hV, haU, hbV, hUO, h3⟩ := key
    by_cases h : a = b
    · -- a one-point set
      have hAO : (({a} : Finset X) : Set X) = A := by rw [hAb, ← h]; simp
      have h4 := eventually_close (V := fun _ => O) (S := {a}) (fun _ => hO) (by simpa using haO)
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      simpa using hA'.1 (hmem A' hA'D)
    · obtain ⟨U₀, V₀, hU₀, hV₀, haU₀, hbV₀, hd⟩ := t2_separation h
      have hAO : (({a, b} : Finset X) : Set X) = A := by rw [hAb]; simp
      have h4 := eventually_close (V := fun x => if x = a then U ∩ U₀ else if x = b then V ∩ V₀
        else univ) (S := {a, b}) (fun x => by
          split_ifs
          · exact hU.inter hU₀
          · exact hV.inter hV₀
          · exact isOpen_univ) (by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · simp [haU, haU₀]
          · rw [Finset.mem_singleton] at hx
            subst hx
            simp [Ne.symm h, hbV, hbV₀])
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      obtain ⟨b', hb', hR'⟩ := hf A' hA'D
      set a' := f A' with ha'
      have hUV : ∀ z ∈ A', z ∈ U ∩ U₀ ∨ z ∈ V ∩ V₀ := by
        intro z hz
        have := hA'.1 hz
        simpa [Ne.symm h] using this
      have hU' : ∃ z ∈ A', z ∈ U ∩ U₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 a (by simp)
        exact ⟨z, hz, by simpa using hz'⟩
      have hV' : ∃ z ∈ A', z ∈ V ∩ V₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 b (by simp)
        exact ⟨z, hz, by simpa [Ne.symm h] using hz'⟩
      have hdis : ∀ z, z ∈ U ∩ U₀ → z ∈ V ∩ V₀ → False := fun z h1 h2 =>
        Set.disjoint_left.1 hd h1.2 h2.2
      rcases hUV a' (hmem A' hA'D) with h5 | h5
      · exact hUO h5.1
      · exfalso
        obtain ⟨z, hz, hzU⟩ := hU'
        rw [hb'] at hz
        rcases hz with rfl | hz
        · exact hdis _ hzU h5
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          have hne : a' ≠ z := by rintro h6; exact hdis z hzU (h6 ▸ h5)
          rcases h3 z hzU.1 a' h5.1 with h6 | h6 | h6
          · exact hne h6.symm
          · exact h6 (hR'.resolve_left hne)
          · exact h h6

end Topology

/-! ### Spaces with countably many clopen sets that separate the points -/

section Separate

variable {X : Type*} [TopologicalSpace X]

theorem weaklyOrderable_of_injective {h : X → ℝ} (hc : Continuous h) (hi : Function.Injective h) :
    WeaklyOrderable X := by
  refine ⟨LinearOrder.lift' h hi, ?_⟩
  refine le_generateFrom ?_
  rintro s ⟨a, rfl | rfl⟩
  · exact isOpen_Ioi.preimage hc
  · exact isOpen_Iio.preimage hc

theorem exists_injection {G : ℕ → Set X} (hG : ∀ k, IsClopen (G k))
    (hsep : ∀ p q, (∀ k, p ∈ G k ↔ q ∈ G k) → p = q) :
    ∃ h : X → ℝ, Continuous h ∧ Function.Injective h := by
  classical
  refine ⟨fun p => Cardinal.cantorFunction (1 / 3) (fun k => decide (p ∈ G k)), ?_, ?_⟩
  · unfold Cardinal.cantorFunction
    refine continuous_tsum (u := fun k => (1 / 3 : ℝ) ^ k) (fun k => ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun k p => ?_)
    · rw [continuous_iff_continuousAt]
      intro p
      by_cases hp : p ∈ G k
      · refine (continuousAt_const (y := (1 / 3 : ℝ) ^ k)).congr ?_
        filter_upwards [(hG k).2.mem_nhds hp] with q hq
        simp [Cardinal.cantorFunctionAux, hq]
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(hG k).1.isOpen_compl.mem_nhds hp] with q hq
        have hq' : q ∉ G k := hq
        simp [Cardinal.cantorFunctionAux, hq']
    · by_cases hp : p ∈ G k <;> simp [Cardinal.cantorFunctionAux, hp]
  · intro p q h
    refine hsep p q fun k => ?_
    have h1 := congrFun (Cardinal.cantorFunction_injective (by norm_num) (by norm_num) h) k
    simpa using h1

theorem totallySeparated_of_clopen {G : ℕ → Set X} (hG : ∀ k, IsClopen (G k))
    (hsep : ∀ p q, (∀ k, p ∈ G k ↔ q ∈ G k) → p = q) : TotallySeparatedSpace X := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro p q hpq
  by_contra h
  push Not at h
  refine hpq (hsep p q fun k => ⟨fun hp => ?_, fun hq => ?_⟩)
  · exact not_not.1 (h (G k) (hG k) hp)
  · by_contra hp
    exact h (G k)ᶜ (hG k).compl hp (not_not.2 hq)

theorem lt_separated {Y : Type*} [LinearOrder Y] {a b : Y} (h : a < b) :
    ∃ U V : Set Y, @IsOpen Y (Preorder.topology Y) U ∧ @IsOpen Y (Preorder.topology Y) V ∧
      a ∈ U ∧ b ∈ V ∧ ∀ a' ∈ U, ∀ b' ∈ V, a' < b' := by
  let := Preorder.topology Y
  have : OrderTopology Y := ⟨rfl⟩
  exact order_separated h

theorem hasSelection_of_weaklyOrderable [T2Space X] [Nonempty X] (h : WeaklyOrderable X) :
    HasSelection (finiteFamily X 2) := by
  obtain ⟨o, ho⟩ := h
  refine hasSelection_two (fun p q => p < q) (fun p q hpq => ?_) (fun p q _ h => ?_)
  · exact ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.1 h) hpq⟩
  · obtain ⟨U, V, hU, hV, hp, hq, h1⟩ := lt_separated h
    exact ⟨U, V, ho U hU, ho V hV, hp, hq, h1⟩

end Separate

/-! ### Selections for discrete sets, and extensions -/

section Extend

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

omit [TopologicalSpace X] in
theorem finite_of_mem {n : ℕ} {S : Set X} (h : S ∈ finiteFamily X n) : S.Finite :=
  Set.finite_of_encard_le_coe h.2

/-- Every selection for the small subsets of a discrete set is continuous. -/
theorem isSelection_of_discrete {Z : Set X} [DiscreteTopology Z] {n : ℕ} {η : Set X → X}
    (h : ∀ S ∈ finiteFamily X n, S ⊆ Z → η S ∈ S) :
    IsSelection {S | S ∈ finiteFamily X n ∧ S ⊆ Z} η := by
  refine ⟨?_, fun S hS => h S hS.1 hS.2⟩
  have h1 : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (x ∈ Z → V ∩ Z ⊆ {x}) := by
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨V, hV, h2⟩ := isOpen_induced_iff.1 (isOpen_discrete ({⟨x, hx⟩} : Set Z))
      refine ⟨V, hV, ?_, fun _ y hy => ?_⟩
      · have : (⟨x, hx⟩ : Z) ∈ Subtype.val ⁻¹' V := by rw [h2]; rfl
        exact this
      · have : (⟨y, hy.2⟩ : Z) ∈ Subtype.val ⁻¹' V := hy.1
        rw [h2] at this
        exact congrArg Subtype.val this
    · exact ⟨Set.univ, isOpen_univ, trivial, fun h => absurd h hx⟩
  choose V hV hxV hVZ using h1
  rintro S ⟨hS, hSZ⟩
  obtain ⟨T, rfl⟩ := (finite_of_mem hS).exists_finset_coe
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [eventually_close (S := T) hV fun x _ => hxV x] with A hA hAZ
  congr 1
  refine Set.Subset.antisymm (fun x hx => ?_) fun y hy => ?_
  · obtain ⟨y, hy, h3⟩ := hA.2 x hx
    have h4 : y = x := hVZ x (hSZ hx) ⟨h3, hAZ.2 hy⟩
    exact h4 ▸ hy
  · obtain ⟨x, hx, h3⟩ := mem_iUnion₂.1 (hA.1 hy)
    have h4 : y = x := hVZ x (hSZ hx) ⟨h3, hAZ.2 hy⟩
    exact h4 ▸ hx

omit [TopologicalSpace X] in
theorem pair_mem (x b : X) : ({x, b} : Set X) ∈ finiteFamily X 2 :=
  ⟨⟨x, Or.inl rfl⟩, (Set.encard_insert_le ({b} : Set X) x).trans (by
    rw [Set.encard_singleton]; norm_num)⟩

/-- The choice from `{x, b}` is locally constant for `x ≠ b`. -/
theorem isOpen_chosen [T2Space X] {f : Set X → X} (hf : IsSelection (finiteFamily X 2) f) (b : X) :
    IsOpen {x | x ≠ b ∧ f {x, b} = x} ∧ IsOpen {x | x ≠ b ∧ f {x, b} = b} := by
  classical
  have key : ∀ x, x ≠ b → ∀ O : Set X, IsOpen O → f {x, b} ∈ O →
      ∀ᶠ x' in 𝓝 x, f {x', b} ∈ O := by
    intro x hx O hO hfO
    have h1 : ∀ᶠ B in 𝓝 ((({x, b} : Finset X)) : Set X), B ∈ finiteFamily X 2 → f B ∈ O := by
      have h2 := hf.1 _ (pair_mem x b)
      have h3 := h2 (hO.mem_nhds hfO)
      rw [Filter.mem_map, mem_nhdsWithin_iff_eventually] at h3
      simpa using h3
    obtain ⟨W, hW, hxW, h2⟩ := exists_close h1
    filter_upwards [(hW x).mem_nhds (hxW x (by simp))] with x' hx'
    refine h2 _ ⟨?_, ?_⟩ (pair_mem x' b)
    · rintro y (rfl | rfl)
      · exact mem_iUnion₂.2 ⟨x, by simp, hx'⟩
      · exact mem_iUnion₂.2 ⟨y, by simp, hxW y (by simp)⟩
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ⟨x', Or.inl rfl, hx'⟩
      · exact ⟨y, Or.inr rfl, hxW y (by simp)⟩
  constructor
  · rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hfx⟩
    obtain ⟨O, V, hO, hV, hxO, hbV, hd⟩ := t2_separation hx
    filter_upwards [key x hx O hO (by rw [hfx]; exact hxO), hO.mem_nhds hxO] with x' h1 h2
    have h3 : x' ≠ b := fun h => Set.disjoint_left.1 hd h2 (h ▸ hbV)
    refine ⟨h3, (hf.2 _ (pair_mem x' b)).resolve_right fun h => ?_⟩
    rw [h] at h1
    exact Set.disjoint_left.1 hd h1 hbV
  · rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hfx⟩
    obtain ⟨O, V, hO, hV, hxO, hbV, hd⟩ := t2_separation hx
    filter_upwards [key x hx V hV (by rw [hfx]; exact hbV), hO.mem_nhds hxO] with x' h1 h2
    have h3 : x' ≠ b := fun h => Set.disjoint_left.1 hd h2 (h ▸ hbV)
    refine ⟨h3, (hf.2 _ (pair_mem x' b)).resolve_left fun h => ?_⟩
    rw [h] at h1
    exact Set.disjoint_left.1 hd h2 h1

/-- If `z`, `a`, `b` form a cycle, then the points between `b` and `a` form a clopen set. -/
theorem isClopen_between [T2Space X] {f : Set X → X} (hf : IsSelection (finiteFamily X 2) f)
    {a b : X} (hab : a ≠ b) (h : f {a, b} = a) :
    IsClopen {x | (x ≠ b ∧ f {x, b} = b) ∧ (x ≠ a ∧ f {x, a} = x)} := by
  refine ⟨?_, (isOpen_chosen hf b).2.inter (isOpen_chosen hf a).1⟩
  have h1 : {x | (x ≠ b ∧ f {x, b} = b) ∧ (x ≠ a ∧ f {x, a} = x)}ᶜ =
      {x | x ≠ b ∧ f {x, b} = x} ∪ {x | x ≠ a ∧ f {x, a} = a} := by
    ext x
    constructor
    · intro hx
      by_cases hxa : x = a
      · subst hxa
        exact Or.inl ⟨hab, h⟩
      by_cases hxb : x = b
      · subst hxb
        refine Or.inr ⟨hxa, ?_⟩
        rw [Set.pair_comm]
        exact h
      rcases hf.2 _ (pair_mem x b) with h2 | h2
      · exact Or.inl ⟨hxb, h2⟩
      · rcases hf.2 _ (pair_mem x a) with h3 | h3
        · exact absurd ⟨⟨hxb, h2⟩, hxa, h3⟩ hx
        · exact Or.inr ⟨hxa, h3⟩
    · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩) ⟨⟨h4, h5⟩, h6, h7⟩
      · exact h4 (h3.symm.trans h5)
      · exact h6 (h7.symm.trans h3)
  rw [← isOpen_compl_iff, h1]
  exact (isOpen_chosen hf b).1.union (isOpen_chosen hf a).2

/-- **The obstruction.** Suppose that every clopen set that contains `z` contains a point of the
discrete set `Z` that is different from `z`, `a` and `b`. Then not every weak selection for `Z` can be
extended. -/
theorem not_extend [T2Space X] {Z : Set X} [DiscreteTopology Z] {z a b : X} (hz : z ∈ Z)
    (ha : a ∈ Z) (hb : b ∈ Z) (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b)
    (h : ∀ W : Set X, IsClopen W → z ∈ W → ∃ c ∈ Z, c ∈ W ∧ c ≠ z ∧ c ≠ a ∧ c ≠ b) :
    ¬ WeakSelectionsExtend Z := by
  classical
  intro hext
  let η : Set X → X := fun S => if a ∈ S ∧ b ∈ S then a else if b ∈ S ∧ z ∈ S then b else
    if z ∈ S then z else if h : (S \ {b}).Nonempty then h.some else b
  have hη : ∀ S ∈ finiteFamily X 2, S ⊆ Z → η S ∈ S := by
    intro S hS _
    change (if a ∈ S ∧ b ∈ S then a else if b ∈ S ∧ z ∈ S then b else
      if z ∈ S then z else if h : (S \ {b}).Nonempty then h.some else b) ∈ S
    split_ifs with h1 h2 h3 h4
    · exact h1.1
    · exact h2.1
    · exact h3
    · exact h4.some_mem.1
    · obtain ⟨x, hx⟩ := hS.1
      by_cases hxb : x = b
      · exact hxb ▸ hx
      · exact absurd ⟨x, hx, hxb⟩ h4
  obtain ⟨f, hf, hfη⟩ := hext η (isSelection_of_discrete hη)
  have hpair : ∀ x y, x ∈ Z → y ∈ Z → f {x, y} = η {x, y} := fun x y hx hy =>
    hfη _ (pair_mem x y) (by rintro _ (rfl | rfl) <;> assumption)
  have h1 : f {a, b} = a := by rw [hpair a b ha hb]; simp [η]
  have h2 : f {z, b} = b := by rw [hpair z b hz hb]; simp [η, hza.symm, hab]
  have h3 : f {z, a} = z := by rw [hpair z a hz ha]; simp [η, hzb.symm, hab.symm]
  obtain ⟨c, hcZ, ⟨⟨-, h4⟩, -⟩, hcz, hca, hcb⟩ := h _ (isClopen_between hf hab h1)
    ⟨⟨hzb, h2⟩, hza, h3⟩
  rw [hpair c b hcZ hb] at h4
  have h5 : η {c, b} = c := by
    have h6 : (({c, b} : Set X) \ {b}).Nonempty := ⟨c, Or.inl rfl, hcb⟩
    have h7 : h6.some = c := by
      have h8 := h6.some_mem
      exact h8.1.resolve_right h8.2
    simp only [η, Set.mem_insert_iff, Set.mem_singleton_iff, hca.symm, hab, hzb, hcz.symm,
      false_and, or_self, and_false, ite_false]
    rw [dite_eq_left h6, h7]
  exact hcb (h5.symm.trans h4)

end Extend

/-! ### The space of summable sets -/

/-- The weights: `w n = 1 / (n + 1)`. Their sum is infinite. -/
noncomputable def w (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem w_pos (n : ℕ) : 0 < w n := by unfold w; positivity

theorem w_le_one (n : ℕ) : w n ≤ 1 := by
  unfold w
  rw [div_le_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

theorem tendsto_w : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The Banach space `ℓ¹`. -/
abbrev Seq := lp (fun _ : ℕ => ℝ) 1

/-- The sets `A ⊆ ℕ` with `∑ n ∈ A, w n < ∞`, as points of `ℓ¹`. -/
def E : Set Seq := {x | ∀ n, x n = 0 ∨ x n = w n}

theorem continuous_coord (n : ℕ) : Continuous fun x : Seq => x n :=
  (continuous_apply n).comp lp.uniformContinuous_coe.continuous

theorem isClosed_E : IsClosed E := by
  have h : E = ⋂ n, {x : Seq | x n = 0 ∨ x n = w n} := by
    ext x
    simp [E]
  rw [h]
  exact isClosed_iInter fun n => (isClosed_eq (continuous_coord n) continuous_const).union
    (isClosed_eq (continuous_coord n) continuous_const)

instance : CompleteSpace E := isClosed_E.completeSpace_coe

theorem sum_single_apply (F : Finset ℕ) (k : ℕ) :
    (∑ n ∈ F, lp.single 1 n (w n) : Seq) k = if k ∈ F then w k else 0 := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hk : k ∈ F
  · rw [Finset.sum_eq_single k (fun n _ hn => lp.single_apply_ne 1 n _ hn.symm)
      (fun h => absurd hk h), lp.single_apply_self, ite_eq_left hk]
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun n hn => lp.single_apply_ne 1 n _ (fun h => hk (h ▸ hn))

/-- The finite sets as points of `E`. -/
noncomputable def pt (F : Finset ℕ) : E := ⟨∑ n ∈ F, lp.single 1 n (w n), fun k => by
  rw [sum_single_apply]
  by_cases hk : k ∈ F
  · exact Or.inr (ite_eq_left hk)
  · exact Or.inl (ite_eq_right hk)⟩

theorem norm_pt (F : Finset ℕ) : ‖(pt F : Seq)‖ = ∑ n ∈ F, w n := by
  have h := lp.norm_sum_single (p := 1) (E := fun _ : ℕ => ℝ) (by simp) w F
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  change ‖∑ n ∈ F, lp.single 1 n (w n)‖ = _
  rw [h]
  exact Finset.sum_congr rfl fun n _ => by rw [Real.norm_eq_abs, abs_of_pos (w_pos n)]

theorem dist_pt_insert {F : Finset ℕ} {n : ℕ} (h : n ∉ F) :
    dist (pt (insert n F)) (pt F) = w n := by
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖∑ k ∈ insert n F, lp.single 1 k (w k) - ∑ k ∈ F, lp.single 1 k (w k)‖ = _
  rw [Finset.sum_insert h, add_sub_cancel_right, lp.norm_single (by simp), Real.norm_eq_abs,
    abs_of_pos (w_pos n)]

theorem not_bounded (N : ℕ) (R : ℝ) : ∃ k, R < ∑ j ∈ Finset.range k, w (N + j) := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨m, hm⟩ := (h.eventually
    (eventually_gt_atTop (R + ∑ j ∈ Finset.range N, w j))).exists_forall_of_atTop
  refine ⟨m, ?_⟩
  have h1 := hm (N + m) (Nat.le_add_left m N)
  have h2 : ∑ i ∈ Finset.range (N + m), 1 / ((i : ℝ) + 1) =
      ∑ j ∈ Finset.range N, w j + ∑ j ∈ Finset.range m, w (N + j) := Finset.sum_range_add w N m
  rw [h2] at h1
  linarith

/-- **The main step.** A bounded clopen set does not contain the empty set. -/
theorem empty_not_mem {U : Set E} (hU : IsClopen U) {R : ℝ} (hR : ∀ x ∈ U, ‖(x : Seq)‖ ≤ R) :
    pt ∅ ∉ U := by
  classical
  intro h0
  -- add the numbers `0, 1, 2, …` one after the other as long as this does not lead out of `U`
  let F : ℕ → Finset ℕ := fun n => Nat.rec ∅
    (fun n F => if pt (insert n F) ∈ U then insert n F else F) n
  have hF : ∀ n, F (n + 1) = if pt (insert n (F n)) ∈ U then insert n (F n) else F n := fun _ => rfl
  have hFU : ∀ n, pt (F n) ∈ U := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [hF]
      split_ifs with h
      · exact h
      · exact ih
  have hlt : ∀ n, ∀ k ∈ F n, k < n := by
    intro n
    induction n with
    | zero => intro k hk; exact absurd hk (Finset.notMem_empty k)
    | succ n ih =>
      intro k hk
      rw [hF] at hk
      split_ifs at hk
      · rcases Finset.mem_insert.1 hk with rfl | hk
        · exact Nat.lt_succ_self _
        · exact (ih k hk).trans (Nat.lt_succ_self n)
      · exact (ih k hk).trans (Nat.lt_succ_self n)
  have hn : ∀ n, n ∉ F n := fun n h => lt_irrefl n (hlt n n h)
  have hstep : ∀ n, dist (pt (F n)) (pt (F (n + 1))) = ∑ k ∈ F (n + 1), w k - ∑ k ∈ F n, w k := by
    intro n
    rw [hF]
    split_ifs with h
    · rw [dist_comm, dist_pt_insert (hn n), Finset.sum_insert (hn n)]
      ring
    · rw [dist_self, sub_self]
  have hsum : Summable fun n => ∑ k ∈ F (n + 1), w k - ∑ k ∈ F n, w k := by
    refine summable_of_sum_range_le (c := R) (fun n => ?_) (fun n => ?_)
    · rw [← hstep]
      exact dist_nonneg
    · rw [Finset.sum_range_sub (fun n => ∑ k ∈ F n, w k)]
      have h1 : ∑ k ∈ F 0, w k = 0 := Finset.sum_empty
      rw [h1, sub_zero, ← norm_pt]
      exact hR _ (hFU n)
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ (fun n => (hstep n).le) hsum)
  have hAU : A ∈ U := hU.1.mem_of_tendsto hA (Eventually.of_forall hFU)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU.2 A hAU
  -- from some place on every number is added
  have hev : ∀ᶠ n in atTop, F (n + 1) = insert n (F n) := by
    filter_upwards [hA.eventually (Metric.ball_mem_nhds A (half_pos hε)),
      tendsto_w.eventually (gt_mem_nhds (half_pos hε))] with n h1 h2
    rw [hF, ite_eq_left]
    refine hball ?_
    have h3 := dist_triangle (pt (insert n (F n))) (pt (F n)) A
    rw [dist_pt_insert (hn n)] at h3
    have h4 : dist (pt (F n)) A < ε / 2 := h1
    exact lt_of_le_of_lt h3 (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hgrow : ∀ k, ∑ j ∈ F (N + k), w j = ∑ j ∈ F N, w j + ∑ j ∈ Finset.range k, w (N + j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, hN (N + k) (Nat.le_add_right N k), Finset.sum_insert (hn _), ih,
        Finset.sum_range_succ]
      ring
  obtain ⟨k, hk⟩ := not_bounded N R
  have h1 := hR _ (hFU (N + k))
  rw [norm_pt, hgrow] at h1
  have h2 : 0 ≤ ∑ j ∈ F N, w j := Finset.sum_nonneg fun j _ => (w_pos j).le
  linarith

theorem exists_pt (x : E) {ε : ℝ} (hε : 0 < ε) : ∃ F, dist (pt F) x < ε := by
  classical
  have h := lp.hasSum_single (p := 1) (E := fun _ : ℕ => ℝ) (by simp) (x : Seq)
  obtain ⟨F, hF⟩ := (h.eventually (Metric.ball_mem_nhds _ hε)).exists
  refine ⟨F.filter fun n => (x : Seq) n ≠ 0, ?_⟩
  have h1 : (pt (F.filter fun n => (x : Seq) n ≠ 0) : Seq) =
      ∑ n ∈ F, lp.single 1 n ((x : Seq) n) := by
    change ∑ n ∈ F.filter (fun n => (x : Seq) n ≠ 0), lp.single 1 n (w n) = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases x.2 n with h2 | h2
    · rw [h2]; simp
    · rw [h2, ite_eq_left (w_pos n).ne']
  rw [Subtype.dist_eq, h1]
  exact hF

/-! ### The space -/

/-- Countably many copies of `E`, and one more point `z`. -/
inductive Sp : Type
  | z : Sp
  | mk (p : ℕ × E) : Sp

/-- The distance to `z`. It is small only for large sets in copies with a large number. -/
noncomputable def ht (p : ℕ × E) : ℝ := max (w p.1) (1 / (1 + ‖(p.2 : Seq)‖))

theorem w_le_ht (p : ℕ × E) : w p.1 ≤ ht p := le_max_left _ _

theorem ht_pos (p : ℕ × E) : 0 < ht p := (w_pos _).trans_le (w_le_ht p)

theorem ht_lipschitz (p q : ℕ × E) : |ht p - ht q| ≤ dist p q := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (le_max_left _ _)
    by_cases h : p.1 = q.1
    · rw [h, sub_self, abs_zero]
      exact dist_nonneg
    · have h1 : (1 : ℝ) ≤ dist p.1 q.1 := Nat.pairwise_one_le_dist h
      refine le_trans ?_ h1
      rw [abs_le]
      constructor <;> linarith [w_pos p.1, w_pos q.1, w_le_one p.1, w_le_one q.1]
  · refine le_trans ?_ (le_max_right _ _)
    rw [Subtype.dist_eq, dist_eq_norm]
    refine le_trans ?_ (abs_norm_sub_norm_le (p.2 : Seq) (q.2 : Seq))
    have h1 : 0 ≤ ‖(p.2 : Seq)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖(q.2 : Seq)‖ := norm_nonneg _
    have h3 : 1 / (1 + ‖(p.2 : Seq)‖) - 1 / (1 + ‖(q.2 : Seq)‖) =
        (‖(q.2 : Seq)‖ - ‖(p.2 : Seq)‖) / ((1 + ‖(p.2 : Seq)‖) * (1 + ‖(q.2 : Seq)‖)) := by
      field_simp
      ring
    rw [h3, abs_div, abs_sub_comm]
    refine div_le_self (abs_nonneg _) ?_
    rw [abs_of_pos (by positivity)]
    nlinarith

/-- The distance. Points can also be joined by a way through `z`. -/
noncomputable def dd : Sp → Sp → ℝ
  | Sp.z, Sp.z => 0
  | Sp.z, Sp.mk q => ht q
  | Sp.mk p, Sp.z => ht p
  | Sp.mk p, Sp.mk q => min (dist p q) (ht p + ht q)

theorem dd_triangle (p q r : Sp) : dd p r ≤ dd p q + dd q r := by
  rcases p with _ | p <;> rcases q with _ | q <;> rcases r with _ | r <;> simp only [dd]
  · simp
  · simp
  · linarith [ht_pos q]
  · have h1 := (abs_le.1 (ht_lipschitz q r)).1
    rcases min_choice (dist q r) (ht q + ht r) with h | h <;> rw [h] <;> linarith [ht_pos q]
  · simp
  · exact min_le_right _ _
  · have h1 := (abs_le.1 (ht_lipschitz p q)).2
    rcases min_choice (dist p q) (ht p + ht q) with h | h <;> rw [h] <;> linarith [ht_pos q]
  · have h1 := (abs_le.1 (ht_lipschitz p q)).2
    have h2 := (abs_le.1 (ht_lipschitz q r)).1
    have h3 := dist_triangle p q r
    have h4 := min_le_left (dist p r) (ht p + ht r)
    have h5 := min_le_right (dist p r) (ht p + ht r)
    rcases min_choice (dist p q) (ht p + ht q) with h | h <;>
      rcases min_choice (dist q r) (ht q + ht r) with h' | h' <;> rw [h, h'] <;>
      linarith [ht_pos q]

noncomputable instance : MetricSpace Sp where
  dist := dd
  dist_self p := by
    rcases p with _ | p
    · rfl
    · simp only [dd, dist_self]
      exact min_eq_left (by linarith [ht_pos p])
  dist_comm p q := by
    rcases p with _ | p <;> rcases q with _ | q <;> simp only [dd]
    rw [dist_comm, add_comm]
  dist_triangle := dd_triangle
  eq_of_dist_eq_zero {p q} h := by
    change dd p q = 0 at h
    rcases p with _ | p <;> rcases q with _ | q
    · rfl
    · exact absurd h (ht_pos q).ne'
    · exact absurd h (ht_pos p).ne'
    · change min (dist p q) (ht p + ht q) = 0 at h
      rcases min_choice (dist p q) (ht p + ht q) with h1 | h1 <;> rw [h1] at h
      · rw [eq_of_dist_eq_zero h]
      · linarith [ht_pos p, ht_pos q]

theorem dist_mk_z (p : ℕ × E) : dist (Sp.mk p) Sp.z = ht p := rfl

theorem dist_mk (p q : ℕ × E) : dist (Sp.mk p) (Sp.mk q) = min (dist p q) (ht p + ht q) := rfl

theorem dist_mk_le (p q : ℕ × E) : dist (Sp.mk p) (Sp.mk q) ≤ dist p q := min_le_left _ _

/-- Near a point of a copy the distance is the old one. -/
theorem near_mk {p : ℕ × E} {δ : ℝ} (hδ : δ ≤ ht p) {q : Sp} (h : dist q (Sp.mk p) < δ) :
    ∃ r, q = Sp.mk r ∧ dist r p < δ := by
  rcases q with _ | r
  · rw [dist_comm, dist_mk_z] at h
    exact absurd h (not_lt.2 hδ)
  · refine ⟨r, rfl, ?_⟩
    rw [dist_mk] at h
    rcases min_lt_iff.1 h with h | h
    · exact h
    · linarith [ht_pos r]

instance : CompleteSpace Sp := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have h1 : CauchySeq fun k => dist (u k) Sp.z :=
    (LipschitzWith.dist_left Sp.z).uniformContinuous.comp_cauchySeq hu
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete h1
  have hl0 : 0 ≤ l := ge_of_tendsto' hl fun k => dist_nonneg
  rcases hl0.eq_or_lt with h0 | h0
  · subst h0
    exact ⟨Sp.z, tendsto_iff_dist_tendsto_zero.2 hl⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually (lt_mem_nhds (half_lt_self h0)))
    have h2 : ∀ k, ∃ p, u (N + k) = Sp.mk p ∧ l / 2 < ht p := by
      intro k
      have h3 := hN (N + k) (Nat.le_add_right N k)
      rcases hq : u (N + k) with _ | p
      · rw [hq, dist_self] at h3
        linarith
      · rw [hq, dist_mk_z] at h3
        exact ⟨p, rfl, h3⟩
    choose p hp hpl using h2
    have h3 : CauchySeq p := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨M, hM⟩ := hu (min ε l) (lt_min hε h0)
      refine ⟨M, fun m hm n hn => ?_⟩
      have h4 := hM (N + m) (hm.trans (Nat.le_add_left m N)) (N + n)
        (hn.trans (Nat.le_add_left n N))
      rw [hp, hp, dist_mk] at h4
      rcases min_lt_iff.1 h4 with h5 | h5
      · exact h5.trans_le (min_le_left _ _)
      · have h6 := h5.trans_le (min_le_right _ _)
        linarith [hpl m, hpl n]
    obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete h3
    refine ⟨Sp.mk q, ?_⟩
    rw [← tendsto_add_atTop_iff_nat N, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (tendsto_iff_dist_tendsto_zero.1 hq)
    rw [add_comm k N, hp]
    exact dist_mk_le _ _

instance : SeparableSpace Sp := by
  refine ⟨⟨insert Sp.z (Set.range fun a : ℕ × Finset ℕ => Sp.mk (a.1, pt a.2)),
    (Set.countable_range _).insert _, fun p => ?_⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases p with _ | ⟨n, x⟩
  · exact ⟨Sp.z, Or.inl rfl, by rwa [dist_self]⟩
  · obtain ⟨F, hF⟩ := exists_pt x hε
    refine ⟨_, Or.inr ⟨(n, F), rfl⟩, (dist_mk_le _ _).trans_lt ?_⟩
    rw [dist_comm, Prod.dist_eq]
    exact max_lt (by rwa [dist_self]) hF

/-! ### Clopen sets -/

/-- The copies, and their parts where a given coordinate is not zero. -/
def G (i : ℕ × Option ℕ) : Set Sp :=
  {p | ∃ x : E, p = Sp.mk (i.1, x) ∧ ∀ j ∈ i.2, (x : Seq) j ≠ 0}

theorem z_not_mem (i : ℕ × Option ℕ) : Sp.z ∉ G i := by
  rintro ⟨x, h, -⟩
  exact Sp.noConfusion h

theorem mk_mem {i : ℕ × Option ℕ} {p : ℕ × E} :
    Sp.mk p ∈ G i ↔ p.1 = i.1 ∧ ∀ j ∈ i.2, (p.2 : Seq) j ≠ 0 := by
  constructor
  · rintro ⟨x, h, h1⟩
    obtain rfl := Sp.mk.inj h
    exact ⟨rfl, h1⟩
  · rintro ⟨h, h1⟩
    exact ⟨p.2, congrArg Sp.mk (Prod.ext h rfl), h1⟩

theorem coord_eq {x y : E} {j : ℕ} (h : dist x y < w j) : (x : Seq) j = (y : Seq) j := by
  have h1 : |(x : Seq) j - (y : Seq) j| < w j := by
    refine lt_of_le_of_lt ?_ h
    rw [Subtype.dist_eq, dist_eq_norm]
    exact lp.norm_apply_le_norm (by simp) ((x : Seq) - (y : Seq)) j
  rcases x.2 j with h2 | h2 <;> rcases y.2 j with h3 | h3 <;> rw [h2, h3] at h1 ⊢
  · rw [zero_sub, abs_neg, abs_of_pos (w_pos j)] at h1
    exact absurd h1 (lt_irrefl _)
  · rw [sub_zero, abs_of_pos (w_pos j)] at h1
    exact absurd h1 (lt_irrefl _)

theorem isClopen_of_near {S : Set Sp} (h : ∀ p, ∃ δ > 0, ∀ q, dist q p < δ → (q ∈ S ↔ p ∈ S)) :
    IsClopen S := by
  have h1 : ∀ T : Set Sp, (∀ p, ∃ δ > 0, ∀ q, dist q p < δ → (q ∈ T ↔ p ∈ T)) → IsOpen T := by
    intro T hT
    rw [Metric.isOpen_iff]
    intro p hp
    obtain ⟨δ, hδ, h2⟩ := hT p
    exact ⟨δ, hδ, fun q hq => (h2 q hq).2 hp⟩
  refine ⟨⟨h1 Sᶜ fun p => ?_⟩, h1 S h⟩
  obtain ⟨δ, hδ, h2⟩ := h p
  exact ⟨δ, hδ, fun q hq => not_congr (h2 q hq)⟩

theorem isClopen_G (i : ℕ × Option ℕ) : IsClopen (G i) := by
  obtain ⟨n, j⟩ := i
  refine isClopen_of_near fun p => ?_
  rcases p with _ | p
  · refine ⟨w n, w_pos n, fun q hq => iff_of_false (fun h => ?_) (z_not_mem _)⟩
    obtain ⟨x, rfl, -⟩ := h
    rw [dist_mk_z] at hq
    exact absurd hq (not_lt.2 (w_le_ht (n, x)))
  · have hw : ∀ j : Option ℕ, ∃ δ > 0, δ ≤ (1 : ℝ) ∧ ∀ k ∈ j, δ ≤ w k := by
      intro j
      rcases j with _ | k
      · exact ⟨1, one_pos, le_rfl, fun k hk => by simp at hk⟩
      · refine ⟨w k, w_pos k, w_le_one k, fun k' hk' => ?_⟩
        rw [Option.mem_some_iff.1 hk']
    obtain ⟨δ, hδ, hδ1, hδw⟩ := hw j
    refine ⟨min δ (ht p), lt_min hδ (ht_pos p), fun q hq => ?_⟩
    obtain ⟨r, rfl, hr⟩ := near_mk (min_le_right _ _) hq
    have h1 := hr.trans_le (min_le_left _ _)
    rw [Prod.dist_eq] at h1
    have h2 : r.1 = p.1 := by
      by_contra h3
      have h4 : (1 : ℝ) ≤ dist r.1 p.1 := Nat.pairwise_one_le_dist h3
      linarith [(le_max_left _ _).trans_lt h1]
    rw [mk_mem, mk_mem, h2]
    refine and_congr_right fun _ => forall₂_congr fun k hk => ?_
    rw [coord_eq (((le_max_right _ _).trans_lt h1).trans_le (hδw k hk))]

theorem G_separates (p q : Sp) (h : ∀ i, p ∈ G i ↔ q ∈ G i) : p = q := by
  have h0 : ∀ r : ℕ × E, Sp.mk r ∈ G (r.1, none) := fun r =>
    mk_mem.2 ⟨rfl, fun j hj => by simp at hj⟩
  rcases p with _ | p <;> rcases q with _ | q
  · rfl
  · exact absurd ((h _).2 (h0 q)) (z_not_mem _)
  · exact absurd ((h _).1 (h0 p)) (z_not_mem _)
  · have h1 : q.1 = p.1 := (mk_mem.1 ((h _).1 (h0 p))).1
    have h2 : p.2 = q.2 := by
      refine Subtype.ext (lp.ext (funext fun j => ?_))
      have h3 := h (p.1, some j)
      rw [mk_mem, mk_mem] at h3
      simp only [h1, true_and, Option.mem_some_iff, forall_eq'] at h3
      rcases p.2.2 j with h4 | h4 <;> rcases q.2.2 j with h5 | h5
      · rw [h4, h5]
      · exact absurd h4 (h3.2 (by rw [h5]; exact (w_pos j).ne'))
      · exact absurd h5 (h3.1 (by rw [h4]; exact (w_pos j).ne'))
      · rw [h4, h5]
    rw [Prod.ext h1.symm h2]

/-- Every clopen set that contains `z` contains the empty set of almost every copy. -/
theorem clopen_z {W : Set Sp} (hW : IsClopen W) (hz : Sp.z ∈ W) :
    ∃ N, ∀ n ≥ N, Sp.mk (n, pt ∅) ∈ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW.2 _ hz
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_w.eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn => ?_⟩
  by_contra h
  have hc : Continuous fun x : E => Sp.mk (n, x) := by
    refine continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun y => dist_mk_le _ _) ?_
    have h1 : Tendsto (fun y : E => dist y x) (𝓝 x) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 tendsto_id
    refine h1.congr fun y => ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  refine empty_not_mem (hW.compl.preimage hc) (R := 1 / ε) (fun x hx => ?_) h
  by_contra h1
  refine hx (hball ?_)
  rw [Metric.mem_ball, dist_mk_z]
  refine max_lt (hN n hn) ?_
  have h2 : 1 / ε < 1 + ‖(x : Seq)‖ := by linarith [not_le.1 h1]
  rw [div_lt_iff₀ (by linarith [norm_nonneg (x : Seq)])]
  rwa [div_lt_iff₀ hε, mul_comm] at h2

/-! ### The discrete set -/

/-- The point `z` and the empty sets of all copies. -/
noncomputable def Z : Set Sp := insert Sp.z (Set.range fun n => Sp.mk (n, pt ∅))

theorem ht_empty (n : ℕ) : ht (n, pt ∅) = 1 := by
  have h : ‖(pt ∅ : Seq)‖ = 0 := by rw [norm_pt, Finset.sum_empty]
  change max (w n) (1 / (1 + ‖(pt ∅ : Seq)‖)) = 1
  rw [h, add_zero, div_one]
  exact max_eq_right (w_le_one n)

theorem Z_pairwise : Z.Pairwise fun p q => (1 : ℝ) ≤ dist p q := by
  have h1 : ∀ n, (1 : ℝ) ≤ dist (Sp.mk (n, pt ∅)) Sp.z := fun n => (ht_empty n).ge
  rintro p (rfl | ⟨n, rfl⟩) q (rfl | ⟨m, rfl⟩) hpq
  · exact absurd rfl hpq
  · rw [dist_comm]
    exact h1 m
  · exact h1 n
  · have h2 : n ≠ m := fun h => hpq (by rw [h])
    change 1 ≤ min (dist (n, pt ∅) (m, pt ∅)) (ht (n, pt ∅) + ht (m, pt ∅))
    rw [ht_empty, ht_empty, Prod.dist_eq]
    exact le_min ((Nat.pairwise_one_le_dist h2).trans (le_max_left _ _)) (by norm_num)

instance : DiscreteTopology Z := DiscreteTopology.of_forall_le_dist one_pos fun p q hpq =>
  Z_pairwise p.2 q.2 fun h => hpq (Subtype.ext h)

/-! ### Metric spaces are strongly collectionwise Hausdorff -/

theorem stronglyCollectionwiseHausdorff_of_metric (X : Type*) [MetricSpace X] :
    StronglyCollectionwiseHausdorff X := by
  intro Z hZ hd
  -- the distance from `z ∈ Z` to the other points of `Z` is at least `r z > 0`
  have h1 : ∀ z, ∃ r > 0, r ≤ (1 : ℝ) ∧ (z ∈ Z → ∀ z' ∈ Z, z' ≠ z → r ≤ dist z' z) := by
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨V, hV, h2⟩ := isOpen_induced_iff.1 (isOpen_discrete ({⟨z, hz⟩} : Set Z))
      have h3 : z ∈ V := by
        have : (⟨z, hz⟩ : Z) ∈ Subtype.val ⁻¹' V := by rw [h2]; rfl
        exact this
      obtain ⟨r, hr, h4⟩ := Metric.isOpen_iff.1 hV z h3
      refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun _ z' hz' hne => ?_⟩
      by_contra h5
      have h6 : (⟨z', hz'⟩ : Z) ∈ Subtype.val ⁻¹' V :=
        h4 (Metric.mem_ball.2 ((not_le.1 h5).trans_le (min_le_left _ _)))
      rw [h2] at h6
      exact hne (congrArg Subtype.val h6)
    · exact ⟨1, one_pos, le_rfl, fun h => absurd h hz⟩
  choose r hr hr1 hrd using h1
  refine ⟨fun z => Metric.ball z (r z / 4), fun z _ => ⟨Metric.isOpen_ball,
    Metric.mem_ball_self (by linarith [hr z])⟩, fun x => ?_⟩
  -- a ball around `x` that contains no point of `Z` except possibly `x`
  obtain ⟨ε, hε, h2⟩ : ∃ ε > 0, ∀ z ∈ Z, z ≠ x → ε ≤ dist z x := by
    by_cases hx : x ∈ Z
    · exact ⟨r x, hr x, fun z hz hne => hrd x hx z hz hne⟩
    · obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 hZ.isOpen_compl x hx
      exact ⟨ε, hε, fun z hz _ => not_lt.1 fun h => h3 (Metric.mem_ball.2 h) hz⟩
  refine ⟨Metric.ball x (ε / 8), Metric.ball_mem_nhds x (by linarith), ?_⟩
  rintro z hz z' hz' ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩
  by_contra hne
  have h3 := hrd z hz z' hz' (Ne.symm hne)
  have h4 := hrd z' hz' z hz hne
  rw [dist_comm] at h4
  rw [Metric.mem_ball] at hp hpx hq hqx
  have h5 : dist z' z ≤ dist q z' + dist q x + (dist p x + dist p z) := by
    have h6 := dist_triangle4 z' q p z
    have h7 := dist_triangle_right q p x
    rw [dist_comm z' q] at h6
    linarith
  -- one of the two points is not `x`
  have h6 : ∀ y ∈ Z, y ≠ x → ∀ s, dist s y < r y / 4 → dist s x < ε / 8 → ε / 2 ≤ r y := by
    intro y hy hyx s hs hsx
    have h7 := h2 y hy hyx
    have h8 := dist_triangle_left y x s
    linarith
  by_cases hzx : z = x
  · have h7 := h6 z' hz' (fun h => hne (hzx.trans h.symm)) q hq hqx
    linarith [hr z, hr z']
  · have h7 := h6 z hz hzx p hp hpx
    linarith [hr z, hr z']

/-! ### The result -/

/-- There are a complete separable metric space `X` that is weakly orderable and in which every point
is an intersection of clopen sets, and a closed discrete countable set `Z ⊆ X`, such that not every
weak selection for `Z` can be extended to a continuous weak selection for `X`. -/
theorem exists_space : ∃ (X : Type) (_ : MetricSpace X), CompleteSpace X ∧ SeparableSpace X ∧
    TotallySeparatedSpace X ∧ WeaklyOrderable X ∧ HasSelection (finiteFamily X 2) ∧
    ∃ Z : Set X, IsClosed Z ∧ Z.Countable ∧ DiscreteTopology Z ∧ ¬ WeakSelectionsExtend Z := by
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × Option ℕ)
  have h1 : ∀ k, IsClopen (G (e k)) := fun k => isClopen_G _
  have h2 : ∀ p q : Sp, (∀ k, p ∈ G (e k) ↔ q ∈ G (e k)) → p = q := fun p q h =>
    G_separates p q fun i => by
      obtain ⟨k, rfl⟩ := he i
      exact h k
  obtain ⟨h, hc, hi⟩ := exists_injection h1 h2
  have hw := weaklyOrderable_of_injective hc hi
  have : Nonempty Sp := ⟨Sp.z⟩
  have hmk : ∀ {n m : ℕ}, n ≠ m → Sp.mk (n, pt ∅) ≠ Sp.mk (m, pt ∅) := fun hnm h =>
    hnm (congrArg Prod.fst (Sp.mk.inj h))
  have hz : ∀ n, Sp.z ≠ Sp.mk (n, pt ∅) := fun n h => Sp.noConfusion h
  refine ⟨Sp, inferInstance, inferInstance, inferInstance, totallySeparated_of_clopen h1 h2, hw,
    hasSelection_of_weaklyOrderable hw, Z, Metric.isClosed_of_pairwise_le_dist one_pos Z_pairwise,
    (Set.countable_range _).insert _, inferInstance, ?_⟩
  refine not_extend (z := Sp.z) (a := Sp.mk (0, pt ∅)) (b := Sp.mk (1, pt ∅)) (Or.inl rfl)
    (Or.inr ⟨0, rfl⟩) (Or.inr ⟨1, rfl⟩) (hz 0) (hz 1) (hmk zero_ne_one) fun W hW hzW => ?_
  obtain ⟨N, hN⟩ := clopen_z hW hzW
  exact ⟨Sp.mk (N + 2, pt ∅), Or.inr ⟨N + 2, rfl⟩, hN _ (Nat.le_add_right N 2), (hz _).symm,
    hmk (by omega), hmk (by omega)⟩

/-- The answer to Question 6 is negative, also for metrizable spaces. -/
theorem question_6 : ¬ ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [TotallySeparatedSpace X], HasSelection (finiteFamily X 2) →
      ∀ Z : Set X, IsClosed Z → DiscreteTopology Z → WeakSelectionsExtend Z := by
  intro h
  obtain ⟨X, _, -, -, _, -, h1, Z, h2, -, h3, h4⟩ := exists_space
  exact h4 (h X h1 Z h2 h3)

/-- The answer to Question 5 is negative. -/
theorem question_5 : ¬ ∀ (X : Type) [TopologicalSpace X] [T4Space X] [TotallySeparatedSpace X],
    HasSelection (finiteFamily X 2) →
      ∀ Z : Set X, IsClosed Z → Z.Countable → DiscreteTopology Z → WeakSelectionsExtend Z := by
  intro h
  obtain ⟨X, _, -, -, _, -, h1, Z, h2, h3, h4, h5⟩ := exists_space
  exact h5 (h X h1 Z h2 h3 h4)

/-- The answer to Question 3 is negative. -/
theorem question_3 : ¬ ∀ (X : Type) [TopologicalSpace X] [T2Space X] [TotallySeparatedSpace X],
    StronglyCollectionwiseHausdorff X → HasSelection (finiteFamily X 2) →
      ∀ Z : Set X, IsClosed Z → DiscreteTopology Z → WeakSelectionsExtend Z := by
  intro h
  obtain ⟨X, _, -, -, _, -, h1, Z, h2, -, h3, h4⟩ := exists_space
  exact h4 (h X (stronglyCollectionwiseHausdorff_of_metric X) h1 Z h2 h3)

end Discrete

#print axioms Discrete.exists_space
#print axioms Discrete.question_3
#print axioms Discrete.question_5
#print axioms Discrete.question_6
