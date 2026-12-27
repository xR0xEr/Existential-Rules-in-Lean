/-
Copyright 2026 Lukas Gerlach
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import BasicLeanDatastructures.Function.Repetition
public import ExistentialRules.Models.Basic

open CustomBasicDatastructures

/-!
# Cores

In this file, we define cores of fact sets. Namely, we define `FactSet.isWeakCore` and `FactSet.isStrongCore`.
`FactSet`s that are models and cores are interesting since there are (intuitively speaking) the smallest possible models.
Under certain condition, the chase is able to produce a core directly, which is very desirable since the result of the chase is also always a universal model.
But this is discussed in other files. Here, we are only concerned with the definition of cores on `FactSet`s and some of their properties.
-/

public section

/-- Restrict a function to the elements of a set. -/
@[expose]
def CustomBasicDatastructures.Set.restrict {α : Type u} {β : Type v}
    (s : Set α) (f : α → β) : {x // x ∈ s} → β :=
  fun x => f x.val

namespace GroundTermMapping

/-!
## Strong GroundTermMappings (and Homomorphisms)

Intuitively, a homomorphism is `strong` if it not only retains membership but also non-membership.
We define being `strong` as a standalone property for `GroundTermMapping`s
without requiring any additional properties for the underlying `GroundTermMapping`.
-/

variable {sig : Signature} [DecidableEq sig.C] [DecidableEq sig.V] [DecidableEq sig.P]

/-- A `GroundTermMapping` is strong for `FactSet`s $A$ and $B$ if each element not in $A$, its mapping is not in $B$. However, we only demand this for elements that only feature terms from a given domain because we do not want to care about the mapping of terms outside the domain. -/
@[expose]
def strong (h : GroundTermMapping sig) (domain : Set (GroundTerm sig)) (A B : FactSet sig) : Prop :=
  ∀ (e : Fact sig), (∀ t, t ∈ e.terms -> t ∈ domain) -> ¬ e ∈ A -> ¬ (h.applyFact e) ∈ B

/-- If the composition of two mappings is strong from $A$ to $C$ and the second mapping is a homomorphism from $B$ to $C$, then the first mapping is strong from $A$ to $B$. -/
@[grind ->]
theorem strong_of_compose_strong (g h : GroundTermMapping sig) (domain : Set (GroundTerm sig)) (A B C : FactSet sig) :
    h.isHomomorphism B C -> GroundTermMapping.strong (h ∘ g) domain A C -> g.strong domain A B := by
  intro h_hom compose_strong
  intro e e_dom e_not_mem_a e_mem_b
  apply compose_strong e
  . exact e_dom
  . exact e_not_mem_a
  . apply h_hom.right (GroundTermMapping.applyFact (h ∘ g) e)
    rw [GroundTermMapping.mem_applyFactSet]
    exists (g.applyFact e)
    constructor
    . exact e_mem_b
    . simp

/-- A `GroundTermMapping` is an isomorphism from `FactSet` A to B if
it is a homomorphism from A to B, it is strong, injective, and surjective. -/
@[expose]
def isIsomorphism (h : GroundTermMapping sig) (A B : FactSet sig) : Prop :=
  h.isHomomorphism A B ∧ h.strong A.terms A B ∧ Function.injectiveSet h A.terms ∧ Function.surjectiveSet h A.terms B.terms

/-- Composing `h'` after `h` gives the identity on the given source terms. -/
@[expose]
def left_inverse (h h' : GroundTermMapping sig) (domain : Set (GroundTerm sig) := fun _ => True) : Prop :=
  domain.restrict (h' ∘ h) = domain.restrict id

/-- Composing `h` after `h'` gives the identity on the given target terms. -/
@[expose]
def right_inverse (h h' : GroundTermMapping sig) (domain : Set (GroundTerm sig) := fun _ => True) : Prop :=
  domain.restrict (h ∘ h') = domain.restrict id

/-- A left inverse recovers each source term in the domain. -/
theorem left_inverse_iff {h h' : GroundTermMapping sig}
    {domain : Set (GroundTerm sig)} :
    left_inverse h h' domain ↔ ∀ x ∈ domain, h' (h x) = x :=
  ⟨fun eq x hx => congrFun eq ⟨x, hx⟩,
   fun inv => funext (fun x => inv x.val x.property)⟩

/-- A right inverse gives a preimage of each target term in the domain. -/
theorem right_inverse_iff {h h' : GroundTermMapping sig}
    {domain : Set (GroundTerm sig)} :
    right_inverse h h' domain ↔ ∀ y ∈ domain, h (h' y) = y :=
  left_inverse_iff (h := h') (h' := h)

/-- Invert `h` on the image of the terms of `A`, fixing every term outside
that image. The implicit proofs restrict use to mappings injective on
`A.terms` and surjective onto `B.terms`. -/
@[expose]
noncomputable def inverseMapping (h : GroundTermMapping sig) (A B : FactSet sig)
    {_inj : Function.injectiveSet h A.terms} {_surj : Function.surjectiveSet h A.terms B.terms} :
    GroundTermMapping sig := by
  classical
  exact fun y => if hy : ∃ x ∈ A.terms, h x = y then Classical.choose hy else y

/-- The inverse recovers every source term by uniqueness of its preimage. -/
theorem inverseMapping_is_left_inverse {A B : FactSet sig} {h : GroundTermMapping sig}
    (inj : Function.injectiveSet h A.terms) (surj : Function.surjectiveSet h A.terms B.terms) :
    left_inverse h (h.inverseMapping A B (_inj := inj) (_surj := surj)) A.terms := by
  rw [left_inverse_iff]
  intro x hx
  have pre : ∃ t ∈ A.terms, h t = h x := ⟨x, hx, rfl⟩
  rw [inverseMapping, dite_eq_left pre]
  exact inj _ _ (Classical.choose_spec pre).left hx (Classical.choose_spec pre).right

/-- Every target term is the image of its inverse. -/
theorem inverseMapping_is_right_inverse {A B : FactSet sig} {h : GroundTermMapping sig}
    (inj : Function.injectiveSet h A.terms) (surj : Function.surjectiveSet h A.terms B.terms) :
    right_inverse h (h.inverseMapping A B (_inj := inj) (_surj := surj)) B.terms := by
  rw [right_inverse_iff]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := surj y hy
  exact congrArg h (left_inverse_iff.mp (inverseMapping_is_left_inverse inj surj) x hx)

/-- The inverse mapping obtained from the injectivity and surjectivity of an isomorphism. -/
noncomputable abbrev isIsomorphism.inverse {h : GroundTermMapping sig} {A B : FactSet sig}
    (iso : h.isIsomorphism A B) : GroundTermMapping sig :=
  h.inverseMapping A B (_inj := iso.right.right.left) (_surj := iso.right.right.right)

/-- The inverse of an isomorphism is a left inverse on the source terms. -/
theorem isIsomorphism.inverse_is_left_inverse {h : GroundTermMapping sig} {A B : FactSet sig}
    (iso : h.isIsomorphism A B) : left_inverse h iso.inverse A.terms :=
  inverseMapping_is_left_inverse iso.right.right.left iso.right.right.right

/-- The inverse of an isomorphism is a right inverse on the target terms. -/
theorem isIsomorphism.inverse_is_right_inverse {h : GroundTermMapping sig} {A B : FactSet sig}
    (iso : h.isIsomorphism A B) : right_inverse h iso.inverse B.terms :=
  inverseMapping_is_right_inverse iso.right.right.left iso.right.right.right

private theorem map_mem_terms {A B : FactSet sig} {h : GroundTermMapping sig}
    (hom : h.isHomomorphism A B) {t : GroundTerm sig} (ht : t ∈ A.terms) :
    h t ∈ B.terms := by
  apply FactSet.terms_subset_of_subset hom.right
  rw [terms_applyFactSet, Set.mem_map]
  exact ⟨t, ht, rfl⟩

/-- The inverse of an isomorphism is an isomorphism when every constant
occurring as a term in `B` also occurs as a term in `A`. -/
theorem inverseMapping_isIsomorphism {A B : FactSet sig} {h : GroundTermMapping sig}
    (iso : h.isIsomorphism A B)
    (constants : ∀ c, GroundTerm.const c ∈ B.terms → GroundTerm.const c ∈ A.terms) :
    iso.inverse.isIsomorphism B A := by
  have ⟨hom, strong, _, surj⟩ := iso
  have inverse_apply := left_inverse_iff.mp iso.inverse_is_left_inverse
  have apply_inverse := right_inverse_iff.mp iso.inverse_is_right_inverse
  have round_trip (f : Fact sig) (hf : ∀ t ∈ f.terms, t ∈ B.terms) :
      TermMapping.apply_generalized_atom (h ∘ iso.inverse) f = f :=
    TermMapping.apply_generalized_atom_eq_self_of_id_on_terms (h ∘ iso.inverse) f
      (fun t ht => apply_inverse t (hf t ht))
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro c
    by_cases hc : GroundTerm.const c ∈ B.terms
    · simpa only [hom.left] using inverse_apply _ (constants c hc)
    · have absent : ¬ ∃ x ∈ A.terms, h x = GroundTerm.const c := by
        rintro ⟨x, hx, heq⟩
        exact hc (heq ▸ map_mem_terms hom hx)
      exact dite_eq_right absent
  · intro f hf
    obtain ⟨b, hb, rfl⟩ := mem_applyFactSet.mp hf
    apply Classical.byContradiction
    intro absent
    refine strong _ ?_ absent ?_
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      obtain ⟨x, hx, rfl⟩ := surj u ⟨b, hb, hu⟩
      rwa [inverse_apply x hx]
    · unfold applyFact
      rw [← TermMapping.apply_generalized_atom_compose', round_trip b (fun _ ht => ⟨b, hb, ht⟩)]
      exact hb
  · apply strong_of_compose_strong iso.inverse h B.terms B A B hom
    intro f hf absent
    unfold applyFact
    rw [round_trip f hf]
    exact absent
  · intro x y hx hy eq
    calc
      x = h (iso.inverse x) := (apply_inverse x hx).symm
      _ = h (iso.inverse y) := congrArg h eq
      _ = y := apply_inverse y hy
  · intro t ht
    exact ⟨h t, map_mem_terms hom ht, inverse_apply t ht⟩

/-- A homomorphism in the opposite direction ensures that the inverse
fixes constants, even if the given homomorphism is not itself the inverse. -/
theorem isIsomorphism.inverse_isIsomorphism_of_hom {A B : FactSet sig}
    {h back : GroundTermMapping sig} (iso : h.isIsomorphism A B)
    (hom_back : back.isHomomorphism B A) : iso.inverse.isIsomorphism B A := by
  apply inverseMapping_isIsomorphism iso
  intro c hc
  simpa only [hom_back.left] using map_mem_terms hom_back hc

end GroundTermMapping

namespace GroundTermMapping

/-!
## Repetition of GroundTermMappings (and Homomorphisms)

Since homomorphisms are functions over terms, we can repeat them.
Here, we show some nice properties of repeated homomorphisms and endomorphisms in particular.
For example, we prove that a repeated endomorphisms is again an endomorphisms.
-/

variable {sig : Signature} [DecidableEq sig.P] [DecidableEq sig.C] [DecidableEq sig.V]

/-- Repeating a mapping retains the `GroundTermMapping.isIdOnConstants` property. -/
theorem repeat_id_on_const {h : GroundTermMapping sig} (idOnConst : h.isIdOnConstants) : ∀ i, GroundTermMapping.isIdOnConstants (Function.repeat_fun h i) := by
  intro i
  fun_induction Function.repeat_fun h i with
  | case1 => intro c; simp
  | case2 i ih => intro c; rw [Function.comp_apply, ih, idOnConst]

/-- Repeating a mapping retains the `GroundTermMapping.isHomomorphism` property at least for endomorphisms. -/
theorem repeat_isHomomorphism {h : GroundTermMapping sig} {fs : FactSet sig} (hom : h.isHomomorphism fs fs) :
    ∀ i, GroundTermMapping.isHomomorphism (Function.repeat_fun h i) fs fs := by
  intro i
  constructor
  . exact repeat_id_on_const hom.left i
  . fun_induction Function.repeat_fun h i with
    | case1 =>
      intro f f_mem
      rw [GroundTermMapping.mem_applyFactSet] at f_mem
      rcases f_mem with ⟨f', f'_mem, f_eq⟩
      suffices f = f' by rw [this]; exact f'_mem
      rw [f_eq]
      unfold GroundTermMapping.applyFact
      unfold TermMapping.apply_generalized_atom
      simp
    | case2 i ih =>
      unfold applyFactSet
      rw [TermMapping.apply_generalized_atom_set_compose, Function.comp_apply]
      intro f f_mem
      apply hom.right
      apply h.apply_generalized_atom_set_subset_of_subset
      . exact ih
      . exact f_mem

end GroundTermMapping

namespace FactSet

/-!
## Cores Definitions and some of their Properties

Here, we finally define `isWeakCore` and `isStrongCore` and show some of their relations and additional properties. This also involves some more theorems about homomorphisms.
-/

variable {sig : Signature} [DecidableEq sig.P] [DecidableEq sig.C] [DecidableEq sig.V]

/-- A `FactSet` is a weak core if every endomorphisms on the fact set is strong and injective. -/
@[expose]
def isWeakCore (fs : FactSet sig) : Prop :=
  ∀ (h : GroundTermMapping sig), h.isHomomorphism fs fs -> h.strong fs.terms fs fs ∧ Function.injectiveSet h fs.terms

/-- A `FactSet` is a strong core if every endomorphisms on the fact set is strong, injective, and surjective. (By definition, every strong core is a weak core.) -/
@[expose]
def isStrongCore (fs : FactSet sig) : Prop :=
  ∀ (h : GroundTermMapping sig), h.isHomomorphism fs fs -> h.strong fs.terms fs fs ∧ Function.injectiveSet h fs.terms ∧ Function.surjectiveSet h fs.terms fs.terms

/-- We say that a fact set $C$ is a homomorphic subset of another fact set $F$ if $C$ is a subset of $F$ and there is a homomorphism from $F$ to $C$. -/
@[expose]
def homSubset (c fs : FactSet sig) : Prop := c ⊆ fs ∧ (∃ (h : GroundTermMapping sig), h.isHomomorphism fs c)

/-- For a homomorphism on a finite fact set, injectivity implies surjectivity. -/
@[grind ->]
theorem hom_surjective_of_finite_of_injective (fs : FactSet sig) (finite : fs.finite) :
    ∀ (h : GroundTermMapping sig), h.isHomomorphism fs fs -> Function.injectiveSet h fs.terms ->
    Function.surjectiveSet h fs.terms fs.terms := by
  rcases finite with ⟨l, finite⟩
  intro h isHom inj

  let terms_list := (l.map GeneralizedAtom.terms).flatten.eraseDupsKeepRight
  have nodup_terms_list : terms_list.Nodup := by apply List.nodup_eraseDupsKeepRight
  have mem_terms_list : ∀ e, e ∈ fs.terms ↔ e ∈ terms_list := by
    simp only [terms_list]
    intro e
    rw [List.mem_eraseDupsKeepRight]
    unfold FactSet.terms
    simp only [List.mem_flatten, List.mem_map]
    constructor
    . intro h
      rcases h with ⟨f, f_mem, e_mem⟩
      exists f.terms
      constructor
      . exists f; rw [finite.right f]; constructor; exact f_mem; rfl
      . exact e_mem
    . intro h
      rcases h with ⟨ts, h, ts_mem⟩
      rcases h with ⟨f, f_mem, eq⟩
      exists f
      rw [eq]
      rw [← finite.right f]
      constructor <;> assumption
  have closed : Function.closedList h terms_list := by
    simp only [terms_list]
    intro e
    rw [List.mem_eraseDupsKeepRight]
    rw [List.mem_eraseDupsKeepRight]
    simp only [List.mem_flatten, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro f f_mem e_in_f
    let f' := h.applyFact f
    have f'_mem : f' ∈ fs := by
      apply isHom.right
      rw [GroundTermMapping.mem_applyFactSet]
      exists f
      constructor
      . rw [finite.right] at f_mem
        exact f_mem
      . rfl
    exists f'.terms
    constructor
    . exists f'
      constructor
      . rw [finite.right]; exact f'_mem
      . rfl
    . simp only [f', TermMapping.apply_generalized_atom]
      rw [List.mem_map]
      exists e

  rw [Function.surjective_set_list_equiv mem_terms_list mem_terms_list]
  rw [← Function.injective_iff_surjective_of_nodup_of_closed nodup_terms_list closed]
  rw [← Function.injective_set_list_equiv mem_terms_list]
  exact inj

/-- For a homomorphism on a finite fact set, injectivity implies that the homomorphisms is also strong. -/
@[grind ->]
theorem hom_strong_of_finite_of_injective (fs : FactSet sig) (finite : fs.finite) :
    ∀ (h : GroundTermMapping sig), h.isHomomorphism fs fs -> Function.injectiveSet h fs.terms -> h.strong fs.terms fs fs := by
  intro h isHom inj

  intro f ts_mem f_not_mem apply_mem
  apply f_not_mem

  have surj := fs.hom_surjective_of_finite_of_injective finite h isHom inj

  have terms_finite := fs.terms_finite_of_finite finite
  rcases terms_finite with ⟨terms, nodup, equiv⟩
  have equiv' : ∀ e, e ∈ fs.terms ↔ e ∈ terms := by intro _; rw [equiv]

  rw [Function.surjective_set_list_equiv equiv' equiv'] at surj
  have ex_inv := Function.exists_repetition_that_is_inverse_of_surj terms surj
  rcases ex_inv with ⟨k, inv⟩
  have inv_hom : GroundTermMapping.isHomomorphism (Function.repeat_fun h k) fs fs := h.repeat_isHomomorphism isHom k

  suffices GroundTermMapping.applyFact (Function.repeat_fun h k) (h.applyFact f) = f by
    rw [← this]; apply inv_hom.right; apply TermMapping.apply_generalized_atom_mem_apply_generalized_atom_set; exact apply_mem
  unfold GroundTermMapping.applyFact
  rw [← TermMapping.apply_generalized_atom_compose']
  apply TermMapping.apply_generalized_atom_eq_self_of_id_on_terms
  intro t t_mem
  rw [Function.comp_apply]
  apply inv
  rw [equiv]
  apply ts_mem
  exact t_mem

/-- For finite fact sets, `isWeakCore` implies `isStrongCore`. That means that `isWeakCore` and `isStrongCore` are equivalent on finite fact sets. -/
@[grind ->]
theorem isStrongCore_of_isWeakCore_of_finite (fs : FactSet sig) (weakCore : fs.isWeakCore) (finite : fs.finite) : fs.isStrongCore := by
  rcases finite with ⟨l, finite⟩
  unfold isStrongCore
  intro h isHom
  specialize weakCore h isHom
  rcases weakCore with ⟨strong, injective⟩
  constructor
  . exact strong
  constructor
  . exact injective
  . apply hom_surjective_of_finite_of_injective
    . exists l
    . exact isHom
    . exact injective

/-- Each `homSubset` of a finite core is equal to that core. -/
theorem homSubset_eq_self_of_isWeakCore_of_finite {fs1 fs2 : FactSet sig} (homSub : fs1.homSubset fs2) (core : fs2.isWeakCore) (fin : fs2.finite) : fs1 = fs2 := by
  apply Set.ext; intro f; constructor; exact homSub.left f
  intro f_mem
  have strong_core := fs2.isStrongCore_of_isWeakCore_of_finite core fin
  rcases homSub.right with ⟨h, hom⟩
  have h_endo : h.isHomomorphism fs2 fs2 := by constructor; exact hom.left; exact Set.subset_trans hom.right homSub.left
  have h_endo' : h.isHomomorphism fs1 fs1 := by
    constructor; exact hom.left; apply Set.subset_trans _ hom.right; apply TermMapping.apply_generalized_atom_set_subset_of_subset; exact homSub.left
  have h_surj := (strong_core h h_endo).right.right
  rcases fs2.terms_finite_of_finite fin with ⟨terms, _, terms_eq⟩
  have terms_eq : ∀ t, t ∈ fs2.terms ↔ t ∈ terms := by intro _; rw [terms_eq]
  rw [Function.surjective_set_list_equiv terms_eq terms_eq] at h_surj
  rcases Function.exists_repetition_that_is_inverse_of_surj terms h_surj with ⟨k, inv⟩
  suffices GroundTermMapping.applyFact (Function.repeat_fun h k ∘ h) f = f by
    have compose_hom : GroundTermMapping.isHomomorphism (Function.repeat_fun h k ∘ h) fs2 fs1 := by
      apply GroundTermMapping.isHomomorphism_compose; exact hom; apply GroundTermMapping.repeat_isHomomorphism; exact h_endo'
    apply compose_hom.right; rw [← this]; apply TermMapping.apply_generalized_atom_mem_apply_generalized_atom_set; exact f_mem
  apply TermMapping.apply_generalized_atom_eq_self_of_id_on_terms
  intro t t_mem
  apply inv
  rw [← terms_eq]
  exists f

/-- If in a `homSubset` relation a fact from the superset does not appear in the subset, then this fact features a term that is not mapped to itself by any non-zero repetition of the homomorphism. -/
theorem homSubset_fact_missing_means_term_not_reaches_self {fs1 fs2 : FactSet sig} (sub : fs1 ⊆ fs2)
    {h : GroundTermMapping sig} (hom : h.isHomomorphism fs2 fs1)
    {f : Fact sig} (f_mem : f ∈ fs2) (f_nmem : f ∉ fs1) : ∃ t ∈ f.terms, ∀ j ≥ 1, Function.repeat_fun h j t ≠ t := by
  apply Classical.byContradiction
  intro contra
  simp only [not_exists, not_and] at contra
  apply f_nmem

  have : ∃ j, 1 ≤ j ∧ ∀ t, t ∈ f.terms -> (Function.repeat_fun h j) t = t := by
    have repeats_globally := Function.repeat_globally_cyclic_of_each_cyclic f.terms (by
      intro s s_mem
      specialize contra s s_mem
      rw [Classical.not_forall] at contra; rcases contra with ⟨l, contra⟩
      exists l; rw [not_imp, ne_eq, Decidable.not_not] at contra
      exact contra
    )
    rcases repeats_globally with ⟨j, j_le, repeats_globally⟩
    exists j
  rcases this with ⟨j, j_le, each_repeats⟩

  have : GroundTermMapping.applyFact (Function.repeat_fun h j) f = f := by
    simp [GroundTermMapping.applyFact]
    have : f.terms.map (Function.repeat_fun h j) = f.terms := by
      apply List.map_id_of_id_on_all_mem
      intro t t_mem
      apply each_repeats
      exact t_mem
    simp only [TermMapping.apply_generalized_atom, this]
  rw [← this]
  have : GroundTermMapping.isHomomorphism (Function.repeat_fun h j) fs2 fs1 := by
    suffices Function.repeat_fun h j = Function.repeat_fun h (j-1+1) by
      rw [this, Function.repeat_add', Function.repeat_once]
      apply GroundTermMapping.isHomomorphism_compose h (Function.repeat_fun h (j-1)) fs2 fs1 fs1
      . exact hom
      . apply h.repeat_isHomomorphism
        constructor; exact hom.left
        apply Set.subset_trans _ hom.right
        exact TermMapping.apply_generalized_atom_set_subset_of_subset _ _ _ sub
    grind
  apply this.right
  apply TermMapping.apply_generalized_atom_mem_apply_generalized_atom_set
  exact f_mem

/-- As a direct consequence of `homSubset_fact_missing_means_term_not_reaches_self`, we find that the term that is not reached cannot occur anymore, given that the subset is a finite core. -/
theorem homSubset_fact_missing_means_term_missing_of_isWeakCore_of_finite
    {fs1 fs2 : FactSet sig} (wc : fs1.isWeakCore) (homSub : fs1.homSubset fs2) (fin : fs1.finite)
    {f : Fact sig} (f_mem : f ∈ fs2) (f_nmem : f ∉ fs1) : ∃ t ∈ f.terms, t ∉ fs1.terms := by
  rcases homSub.right with ⟨h, hom⟩
  rcases homSubset_fact_missing_means_term_not_reaches_self homSub.left hom f_mem f_nmem
    with ⟨t, t_mem, not_reaches⟩
  exists t; constructor; exact t_mem
  intro t_mem_fs1
  suffices ¬ Function.surjectiveSet h fs1.terms fs1.terms by
    have strong := fs1.isStrongCore_of_isWeakCore_of_finite wc fin
    apply this
    apply (strong h _).right.right
    constructor; exact hom.left
    apply Set.subset_trans _ hom.right
    apply TermMapping.apply_generalized_atom_set_subset_of_subset _ _ _ homSub.left
  intro contra
  rcases FactSet.terms_finite_of_finite _ fin with ⟨terms, _, terms_eq⟩
  have terms_eq : ∀ t, t ∈ fs1.terms ↔ t ∈ terms := by intro _; rw [terms_eq]
  rw [Function.surjective_set_list_equiv terms_eq terms_eq] at contra
  rcases Function.exists_repetition_that_is_inverse_of_surj terms contra with ⟨k, inv⟩
  apply not_reaches k.succ (by simp)
  rw [Function.repeat_succ, Function.repeat_swap_one (f := h)]
  apply inv
  rw [← terms_eq]
  exact t_mem_fs1

/-- A weak core and a strong core with homomorphisms in both directions
admit isomorphisms in both directions. -/
theorem every_weakCore_isomorphic_to_strongCore_of_hom_both_ways
    (sc : FactSet sig) (sc_strong : sc.isStrongCore)
    (wc : FactSet sig) (wc_weak : wc.isWeakCore)
    (h_sc_wc h_wc_sc : GroundTermMapping sig) (h_sc_wc_hom : h_sc_wc.isHomomorphism sc wc) (h_wc_sc_hom : h_wc_sc.isHomomorphism wc sc) :
    ∃ f g : GroundTermMapping sig, f.isIsomorphism wc sc ∧ g.isIsomorphism sc wc := by
  have ⟨strong, inj⟩ := wc_weak (h_sc_wc ∘ h_wc_sc)
    (GroundTermMapping.isHomomorphism_compose _ _ wc sc wc h_wc_sc_hom h_sc_wc_hom)
  have ⟨_, _, surj⟩ := sc_strong (h_wc_sc ∘ h_sc_wc)
    (GroundTermMapping.isHomomorphism_compose _ _ sc wc sc h_sc_wc_hom h_wc_sc_hom)
  have iso : h_wc_sc.isIsomorphism wc sc := by
    refine ⟨h_wc_sc_hom, ?_, Function.injectiveSet_of_injectiveSet_compose inj, ?_⟩
    · exact GroundTermMapping.strong_of_compose_strong h_wc_sc h_sc_wc wc.terms wc sc wc h_sc_wc_hom strong
    · intro t ht
      obtain ⟨u, hu, eq⟩ := surj t ht
      exact ⟨h_sc_wc u, GroundTermMapping.map_mem_terms h_sc_wc_hom hu, eq⟩
  exact ⟨h_wc_sc, iso.inverse, iso, iso.inverse_isIsomorphism_of_hom h_sc_wc_hom⟩

/-- A weak core and a strong core that are homomorphic subsets of the same
fact set admit isomorphisms in both directions. -/
theorem strongCore_unique_up_to_isomorphism_with_respect_to_weak_cores
    (fs : FactSet sig)
    (sc : FactSet sig) (sub_sc : sc.homSubset fs) (sc_strong : sc.isStrongCore)
    (wc : FactSet sig) (sub_wc : wc.homSubset fs) (wc_weak : wc.isWeakCore) :
    ∃ f g : GroundTermMapping sig, f.isIsomorphism wc sc ∧ g.isIsomorphism sc wc := by

  rcases sub_sc with ⟨sub_sc, h_fs_sc, h_fs_sc_hom⟩
  rcases sub_wc with ⟨sub_wc, h_fs_wc, h_fs_wc_hom⟩

  have h_sc_wc_hom : h_fs_wc.isHomomorphism sc wc := by
    constructor
    . exact h_fs_wc_hom.left
    . apply Set.subset_trans (b := h_fs_wc.applyFactSet fs)
      . apply TermMapping.apply_generalized_atom_set_subset_of_subset
        exact sub_sc
      . exact h_fs_wc_hom.right

  have h_wc_sc_hom : h_fs_sc.isHomomorphism wc sc := by
    constructor
    . exact h_fs_sc_hom.left
    . apply Set.subset_trans (b := h_fs_sc.applyFactSet fs)
      . apply TermMapping.apply_generalized_atom_set_subset_of_subset
        exact sub_wc
      . exact h_fs_sc_hom.right

  exact every_weakCore_isomorphic_to_strongCore_of_hom_both_ways sc sc_strong wc wc_weak h_fs_wc h_fs_sc h_sc_wc_hom h_wc_sc_hom

/-- A weak core and a strong core that universally model the same knowledge
base admit isomorphisms in both directions. -/
theorem every_universal_weakCore_isomorphic_to_universal_strongCore
    {kb : KnowledgeBase sig}
    (sc : FactSet sig) (sc_universal : sc.universallyModelsKb kb) (sc_strong : sc.isStrongCore)
    (wc : FactSet sig) (wc_universal : wc.universallyModelsKb kb) (wc_weak : wc.isWeakCore) :
    ∃ f g : GroundTermMapping sig, f.isIsomorphism wc sc ∧ g.isIsomorphism sc wc := by

  rcases sc_universal.right wc wc_universal.left with ⟨h_sc_wc, h_sc_wc_hom⟩
  rcases wc_universal.right sc sc_universal.left with ⟨h_wc_sc, h_wc_sc_hom⟩

  exact every_weakCore_isomorphic_to_strongCore_of_hom_both_ways sc sc_strong wc wc_weak h_sc_wc h_wc_sc h_sc_wc_hom h_wc_sc_hom

/-- A retract `B` of a model `A` is a model. The composition `h ∘ back`
fixes the terms of `B`, so rule witnesses preserve the frontier. -/
theorem retraction_of_model_and_hom_both_ways_is_model {kb : KnowledgeBase sig} {A B : FactSet sig}
    {h back : GroundTermMapping sig}
    (hom : h.isHomomorphism A B) (hom_back : back.isHomomorphism B A)
    (retract : h.right_inverse back B.terms) (model : A.modelsKb kb) :
    B.modelsKb kb := by
  have map_conj {X Y : FactSet sig} {f : GroundTermMapping sig}
      (hf : f.isHomomorphism X Y) (s : GroundSubstitution sig)
      (conj : FunctionFreeConjunction sig) (sub : (s.apply_function_free_conj conj).toSet ⊆ X) :
      (GroundSubstitution.apply_function_free_conj (f ∘ s) conj).toSet ⊆ Y := by
    rw [GroundSubstitution.apply_function_free_conj_compose_of_isIdOnConstants s f hf.left,
      Function.comp_apply, ← TermMapping.apply_generalized_atom_set_toSet]
    exact Set.subset_trans (f.apply_generalized_atom_set_subset_of_subset _ _ sub) hf.right
  constructor
  · intro f hf
    have fixed : h.applyFact f = f :=
      GroundTermMapping.applyFact_eq_self_of_isIdOnConstants_of_isFunctionFree hom.left
        (kb.db.toFactSet.property.right f hf)
    exact hom.right _ (GroundTermMapping.mem_applyFactSet.mpr ⟨f, model.left f hf, fixed.symm⟩)
  · intro r hr s loaded
    obtain ⟨i, hi, witnesses, frontier, head⟩ :=
      model.right r hr (back ∘ s) (map_conj hom_back s r.body loaded)
    refine ⟨i, hi, h ∘ witnesses, ?_, map_conj hom witnesses _ head⟩
    intro v hv
    rw [Function.comp_apply, frontier v hv, Function.comp_apply]
    apply GroundTermMapping.right_inverse_iff.mp retract
    obtain ⟨a, ha, hva⟩ := FunctionFreeConjunction.mem_vars.mp (r.frontier_subset_vars_body hv)
    apply FactSet.terms_subset_of_subset loaded
    rw [FactSet.mem_terms_toSet]
    apply List.mem_flatMap_of_mem (TermMapping.apply_generalized_atom_mem_apply_generalized_atom_list _ _ _ ha)
    exact List.mem_map.mpr ⟨.var v, hva, rfl⟩

/-- Modelhood transfers in both directions along an isomorphism when a
reverse homomorphism ensures that the inverse fixes constants. -/
theorem iso_and_hom_back_of_model_is_model {kb : KnowledgeBase sig}
    {A B : FactSet sig} {h back : GroundTermMapping sig}
    (iso : h.isIsomorphism A B) (hom_back : back.isHomomorphism B A) :
    A.modelsKb kb ↔ B.modelsKb kb := by
  have inverse_hom := (iso.inverse_isIsomorphism_of_hom hom_back).left
  constructor
  · exact retraction_of_model_and_hom_both_ways_is_model iso.left inverse_hom iso.inverse_is_right_inverse
  · exact retraction_of_model_and_hom_both_ways_is_model inverse_hom iso.left iso.inverse_is_left_inverse

/-- Given a model of a `KnowledgeBase`, every strong core of the model is also a model. In general, this does *not* hold for weak cores (in the infinite setting). -/
theorem strong_core_of_model_is_model
    {kb : KnowledgeBase sig}
    (fs : FactSet sig) (fs_model : fs.modelsKb kb)
    (sc : FactSet sig) (sc_sub : sc.homSubset fs) (sc_strong : sc.isStrongCore) :
    sc.modelsKb kb := by
  obtain ⟨h, hom⟩ := sc_sub.right
  have endo : h.isHomomorphism sc sc :=
    ⟨hom.left, Set.subset_trans (h.apply_generalized_atom_set_subset_of_subset _ _ sc_sub.left) hom.right⟩
  have iso : h.isIsomorphism sc sc := ⟨endo, sc_strong h endo⟩
  have inv_iso := GroundTermMapping.inverseMapping_isIsomorphism iso (fun _ => id)
  refine retraction_of_model_and_hom_both_ways_is_model hom ?_ iso.inverse_is_right_inverse fs_model
  exact ⟨inv_iso.left.left, Set.subset_trans inv_iso.left.right sc_sub.left⟩

/-- Building on top of the previous theorem, a strong core of a universal model is not only a model but also universal. -/
theorem strong_core_of_universal_model_is_universal_model
    {kb : KnowledgeBase sig}
    (fs : FactSet sig) (fs_univ_model : fs.universallyModelsKb kb)
    (sc : FactSet sig) (sc_sub : sc.homSubset fs) (sc_strong : sc.isStrongCore) :
    sc.universallyModelsKb kb := by
  have sc_model := strong_core_of_model_is_model fs fs_univ_model.left sc sc_sub sc_strong
  refine ⟨sc_model, ?_⟩
  intro m m_model
  rcases fs_univ_model.right m m_model with ⟨h, h_hom⟩
  refine ⟨h, h_hom.left, ?_⟩
  exact Set.subset_trans (TermMapping.apply_generalized_atom_set_subset_of_subset _ _ _ sc_sub.left) h_hom.right

end FactSet
