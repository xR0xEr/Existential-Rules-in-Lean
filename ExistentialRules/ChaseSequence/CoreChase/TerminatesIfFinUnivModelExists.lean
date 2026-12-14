/-
Copyright 2026 Henrik Tscherny, Lukas Gerlach
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ExistentialRules.ChaseSequence.ChaseBranch
import ExistentialRules.ChaseSequence.Deterministic

import ExistentialRules.ChaseSequence.CoreChase.Basic
public import ExistentialRules.ChaseSequence.CoreChase.CoreChaseBranch

open CustomBasicDatastructures

/-!
# The Core Chase terminates if a finite universal model exists

In this file, we aim to show the result from the title.
THIS IS EXTREMELY PRELIMINARY. A lot of things are still open here.
-/

variable {sig : Signature} [DecidableEq sig.P] [DecidableEq sig.C] [DecidableEq sig.V]
variable {kb : KnowledgeBase sig}

namespace CoreChaseBranch

/-- The initial core chase node contains exactly the database. -/
def initialNode (kb : KnowledgeBase sig) : CoreChaseNode kb.rules where
  facts := kb.db.toFactSet
  origin := none
  facts_contain_origin_result := by intro orig h; simp at h
  core := kb.db.toFactSet
  isWeakCore := kb.db.isWeakCore
  homSubset := FactSet.homSubset_refl

/-- Append a justified active step to a finite core chase skeleton. -/
private theorem appendActiveCoreNode
    (skel : ChaseDerivationSkeleton (CoreChaseNode kb.rules)
      (RestrictedObsolescence sig) kb.rules) (fin : skel.terminates)
    (steps : ∀ suffix, suffix <:+ skel → ∀ next ∈ suffix.next,
      ∃ orig ∈ next.origin, orig.fst.val.active suffix.head.core)
    (new : CoreChaseNode kb.rules)
    (succ : CoreChaseNode.coreChaseNodeInstance.succ (skel.last fin) new)
    (active : ∃ orig ∈ new.origin, orig.fst.val.active (skel.last fin).core) :
    ∃ (extended : ChaseDerivationSkeleton (CoreChaseNode kb.rules)
        (RestrictedObsolescence sig) kb.rules) (extended_fin : extended.terminates),
      extended.head = skel.head ∧ extended.last extended_fin = new ∧
      ∀ suffix, suffix <:+ extended → ∀ next ∈ suffix.next,
        ∃ orig ∈ next.origin, orig.fst.val.active suffix.head.core := by
  let nodes := skel.branch.toList_of_finite fin
  let branch := PossiblyInfiniteList.from_list (nodes ++ [new])
  have head_at : nodes[0]? = some skel.head := by
    rw [PossiblyInfiniteList.getElem?_toList_of_finite, ← PossiblyInfiniteList.head_eq]
    exact (Option.some_get skel.isSome_head).symm
  have nodes_nonempty : nodes ≠ [] := by
    intro empty
    simp [empty] at head_at
  have last_at : nodes[nodes.length - 1]? = some (skel.last fin) := by
    rw [← List.getLast?_eq_getElem?, List.getLast?_eq_some_getLast nodes_nonempty]
    rfl
  have head_eq : branch.head = some skel.head := by
    have nonempty_length : 0 < nodes.length := by
      have hlen : nodes.length ≠ 0 := by
        intro zero
        exact nodes_nonempty (List.length_eq_zero_iff.mp zero)
      omega
    rw [PossiblyInfiniteList.head_eq, PossiblyInfiniteList.get?_from_list,
      List.getElem?_append_left nonempty_length]
    exact head_at
  have steps_at (i : Nat) (before after : CoreChaseNode kb.rules)
      (hb : branch.get? i = some before) (ha : branch.get? (i + 1) = some after) :
      CoreChaseNode.coreChaseNodeInstance.succ before after ∧
        ∃ orig ∈ after.origin, orig.fst.val.active before.core := by
    by_cases old : i + 1 < nodes.length
    · have before_old : skel.branch.get? i = some before := by
        rw [← PossiblyInfiniteList.getElem?_toList_of_finite (fin := fin)]
        simpa only [branch, PossiblyInfiniteList.get?_from_list,
          List.getElem?_append_left (show i < nodes.length by omega)] using hb
      have after_old : skel.branch.get? (i + 1) = some after := by
        rw [← PossiblyInfiniteList.getElem?_toList_of_finite (fin := fin)]
        simpa only [branch, PossiblyInfiniteList.get?_from_list, List.getElem?_append_left old] using ha
      have suffix_mem : skel.branch.drop i <:+ skel.branch := PossiblyInfiniteList.IsSuffix_drop i
      have suffix_head : (skel.branch.drop i).head = some before := by
        simpa using before_old
      let suffix := skel.derivation_for_branch_suffix _ suffix_mem (by simp [suffix_head])
      have suffix_next : after ∈ suffix.next := by
        change after ∈ (skel.branch.drop i).tail.head
        simpa [Option.mem_def] using after_old
      have suffix_head_eq : suffix.head = before :=
        Option.get_of_eq_some suffix.isSome_head suffix_head
      refine ⟨skel.triggers_exist _ suffix_mem before suffix_head after suffix_next, ?_⟩
      simpa only [suffix_head_eq] using steps suffix suffix_mem after suffix_next
    · have ha' := ha
      rw [PossiblyInfiniteList.get?_from_list,
        List.getElem?_append_right (Nat.le_of_not_gt old), List.getElem?_singleton] at ha'
      split at ha'
      next at_end =>
        have boundary : i + 1 = nodes.length := by omega
        have before_lt : i < nodes.length := by omega
        have index_eq : i = nodes.length - 1 := by omega
        have hb' : nodes[i]? = some before := by
          simpa only [branch, PossiblyInfiniteList.get?_from_list,
            List.getElem?_append_left before_lt] using hb
        rw [index_eq, last_at] at hb'
        have hb_eq := Option.some.inj hb'
        have ha_eq := Option.some.inj ha'
        subst before
        subst after
        exact ⟨succ, active⟩
      next => simp at ha'
  have suffix_steps (suffix : PossiblyInfiniteList (CoreChaseNode kb.rules))
      (hsuffix : suffix <:+ branch) (before : CoreChaseNode kb.rules) (hb : before ∈ suffix.head)
      (after : CoreChaseNode kb.rules) (ha : after ∈ suffix.tail.head) :
      CoreChaseNode.coreChaseNodeInstance.succ before after ∧
        ∃ orig ∈ after.origin, orig.fst.val.active before.core := by
    obtain ⟨i, rfl⟩ := PossiblyInfiniteList.IsSuffix_iff.mp hsuffix
    exact steps_at i before after
      (by simpa [Option.mem_def] using hb) (by simpa [Option.mem_def] using ha)
  let extended : ChaseDerivationSkeleton (CoreChaseNode kb.rules)
      (RestrictedObsolescence sig) kb.rules := {
    branch := branch
    isSome_head := by simp [head_eq]
    triggers_exist := fun suffix hsuffix before hb after ha =>
      (suffix_steps suffix hsuffix before hb after ha).left
  }
  have extended_fin : extended.terminates := PossiblyInfiniteList.finite_from_list
  refine ⟨extended, extended_fin, ?_, ?_, ?_⟩
  · exact Option.get_of_eq_some extended.isSome_head head_eq
  · change (branch.toList_of_finite extended_fin).getLast _ = new
    simp [branch]
  · intro suffix hsuffix after ha
    exact (suffix_steps suffix.branch hsuffix suffix.head (by simp [ChaseDerivationSkeleton.head])
      after ha).right

/-- Witnesses for the transported head extend a homomorphism over the source step. -/
private theorem existsHomomorphismOfSatisfiedMappedHead
    {F G : FactSet sig} {h : GroundTermMapping sig} (hom : h.isHomomorphism F G)
    (trg : PreTrigger sig) (i : Nat) (hi : i < trg.rule.head.length)
    (loaded : trg.loaded F)
    (fresh : ∀ t ∈ trg.fresh_terms_for_head_disjunct i hi, t ∉ F.terms)
    (satisfied : (trg.extend_with_groundTermMapping h).satisfied_for_disj G i hi) :
    ∃ extend : GroundTermMapping sig,
      extend.isHomomorphism (F ∪ (trg.mapped_head[i]'(by simpa using hi)).toSet) G := by
  classical
  obtain ⟨witness, witness_frontier, witness_head⟩ := satisfied
  change (witness.apply_function_free_conj trg.rule.head[i]).toSet ⊆ G at witness_head
  let extend : GroundTermMapping sig := fun t =>
    if ht : t ∈ trg.fresh_terms_for_head_disjunct i hi then
      witness (trg.existential_var_for_fresh_term i hi t ht)
    else h t
  have extend_const : extend.isIdOnConstants := by
    intro c
    simp only [extend, trg.constant_not_mem_fresh_terms_for_head_disjunct, ↓reduceDIte]
    exact hom.left
  have same_on_head (a : FunctionFreeAtom sig) (ha : a ∈ trg.rule.head[i]) :
      extend.applyFact (trg.apply_to_function_free_atom i hi a) =
        witness.apply_function_free_atom a := by
    change extend.apply_generalized_atom ((trg.apply_to_var_or_const i hi).apply_generalized_atom a) =
      witness.apply_var_or_const.apply_generalized_atom a
    rw [← TermMapping.apply_generalized_atom_compose']
    apply TermMapping.apply_generalized_atom_congr_left
    intro term term_mem
    change extend (trg.apply_to_var_or_const i hi term) = witness.apply_var_or_const term
    cases term with
    | const c =>
      rw [trg.apply_to_var_or_const_for_const i hi c]
      exact extend_const
    | var v =>
      change extend (trg.apply_to_var_or_const i hi (.var v)) = witness v
      by_cases exists_mem : v ∈ trg.rule.existential_vars_for_head_disjunct i hi
      · rw [trg.apply_to_var_or_const_of_mem_existential_vars i hi v exists_mem]
        have ht := PreTrigger.mem_fresh_terms_of_functional_for_exis_var (trg := trg) exists_mem
        simp only [extend, ht, ↓reduceDIte,
          PreTrigger.existential_var_for_fresh_term_after_functional_term_for_var]
      · rw [trg.apply_to_var_or_const_of_not_mem_existential_vars i hi v exists_mem]
        have vars : v ∈ trg.rule.head[i].vars :=
          FunctionFreeConjunction.mem_vars.mpr ⟨a, ha, term_mem⟩
        have frontier : v ∈ trg.rule.frontier := by
          by_cases in_frontier : v ∈ trg.rule.frontier
          · exact in_frontier
          · exact False.elim (exists_mem (by
              rw [Rule.existential_vars_for_head_disjunct, List.mem_filter, decide_eq_true_eq]
              exact ⟨vars, in_frontier⟩))
        have sub_mem : trg.subs v ∈ F.terms := by
          apply FactSet.terms_subset_of_subset loaded
          rw [FactSet.mem_terms_toSet, PreTrigger.mem_terms_mapped_body_iff]
          exact Or.inr ⟨v, trg.rule.frontier_subset_vars_body frontier, rfl⟩
        have no_fresh : trg.subs v ∉ trg.fresh_terms_for_head_disjunct i hi := by
          intro ht
          exact fresh _ ht sub_mem
        simp only [extend, no_fresh, ↓reduceDIte]
        exact (witness_frontier v frontier).symm
  refine ⟨extend, extend_const, ?_⟩
  intro image himage
  obtain ⟨f, hf, rfl⟩ := GroundTermMapping.mem_applyFactSet.mp himage
  rcases hf with hf | hf
  · apply hom.right
    apply GroundTermMapping.mem_applyFactSet.mpr
    refine ⟨f, hf, ?_⟩
    apply TermMapping.apply_generalized_atom_congr_left
    intro t ht
    have no_fresh : t ∉ trg.fresh_terms_for_head_disjunct i hi :=
      fun in_fresh => fresh t in_fresh ⟨f, hf, ht⟩
    simp [extend, no_fresh]
  · apply witness_head
    rw [List.mem_toSet] at hf ⊢
    rw [← trg.apply_subs_for_mapped_head_eq i hi] at hf
    simp only [GroundSubstitution.apply_function_free_conj,
      TermMapping.apply_generalized_atom_list, List.mem_map] at hf ⊢
    obtain ⟨a, ha, rfl⟩ := hf
    refine ⟨a, ha, ?_⟩
    change witness.apply_function_free_atom a =
      extend.applyFact ((trg.subs_for_mapped_head i hi).apply_function_free_atom a)
    rw [trg.apply_subs_for_atom_eq]
    exact (same_on_head a ha).symm

/-- For deterministic rules, a node in a regular chase branch maps into the last
core of a finite core chase prefix. The prefix starts at the database and every
trigger used in it is active at its application. -/
theorem existsCoreChasePrefixOfRegularNode
    (kb_det : kb.isDeterministic)
    (scb : RegularChaseBranch (RestrictedObsolescence sig) kb)
    (regular : scb.toChaseDerivation.Node) :
    ∃ (skel : ChaseDerivationSkeleton (CoreChaseNode kb.rules)
        (RestrictedObsolescence sig) kb.rules) (fin : skel.terminates),
      skel.head = initialNode kb ∧
      (∀ suffix, suffix <:+ skel → ∀ next ∈ suffix.next,
        ∃ orig ∈ next.origin, orig.fst.val.active suffix.head.core) ∧
      ∃ h : GroundTermMapping sig, h.isHomomorphism regular.val.facts (skel.last fin).core := by
  induction regular using ChaseDerivation.mem_rec with
  | head =>
    let start := initialNode kb
    let branch := PossiblyInfiniteList.from_list [start]
    have no_next (suffix : PossiblyInfiniteList (CoreChaseNode kb.rules))
        (hsuffix : suffix <:+ branch) : suffix.tail.head = none := by
      obtain ⟨i, hi⟩ := PossiblyInfiniteList.IsSuffix_iff.mp hsuffix
      rw [← hi, PossiblyInfiniteList.tail_drop, PossiblyInfiniteList.head_drop]
      simp [branch]
    let skel : ChaseDerivationSkeleton (CoreChaseNode kb.rules)
        (RestrictedObsolescence sig) kb.rules := {
      branch := branch
      isSome_head := by simp [branch, PossiblyInfiniteList.head_eq]
      triggers_exist := by
        intro suffix hsuffix _ _ next hnext
        rw [no_next suffix hsuffix] at hnext
        simp at hnext
    }
    have fin : skel.terminates := PossiblyInfiniteList.finite_from_list
    have hhead : skel.head = start := by
      change branch.head.get _ = start
      simp [branch, PossiblyInfiniteList.head_eq]
    have hlast : skel.last fin = start := by
      change (branch.toList_of_finite fin).getLast _ = start
      simp [branch]
    refine ⟨skel, fin, hhead, ?_, id, ?_⟩
    · intro suffix hsuffix next hnext
      change next ∈ suffix.branch.tail.head at hnext
      rw [no_next suffix.branch hsuffix] at hnext
      simp at hnext
    · rw [hlast]
      change GroundTermMapping.isHomomorphism id scb.head.facts kb.db.toFactSet.val
      have hdb : scb.head.facts = kb.db.toFactSet.val := scb.database_first.left
      rw [hdb]
      exact GroundTermMapping.isHomomorphism_id_of_subset Set.subset_refl
  | step cd2 regular_suffix ih next next_mem =>
    obtain ⟨skel, fin, hhead, hsteps, h, hh⟩ := ih
    have next_eq : cd2.next = some next := by
      simpa only [Option.mem_def] using next_mem
    let orig := (ChaseNode.origin next).get (cd2.isSome_origin_next next_eq)
    let trg := orig.fst
    let disj : Fin trg.val.rule.head.length := orig.snd
    have hsrc : trg.val.loaded cd2.head.facts :=
      (cd2.active_trigger_origin_next next_eq).left
    let mapped := trg.extend_with_groundTermMapping h
    have mapped_loaded : mapped.val.loaded (skel.last fin).core := by
      exact Set.subset_trans
        (PreTrigger.extend_with_groundTermMapping_loaded_of_loaded_of_isIdOnConstants
          hh.left hsrc)
        hh.right
    have original_fresh :
        ∀ t ∈ trg.val.fresh_terms_for_head_disjunct disj.val disj.isLt,
          t ∉ cd2.head.facts.terms := by
      intro t ht present
      have head_mem : cd2.head ∈ scb.toChaseDerivation :=
        ChaseDerivation.mem_of_mem_suffix regular_suffix _ cd2.head_mem
      apply (cd2.active_trigger_origin_next next_eq).right
      apply (RestrictedObsolescence sig).contains_trg_result_implies_cond disj.val disj.isLt
      exact RegularChaseBranch.result_of_trigger_introducing_functional_term_occurs_in_chase
        (cb := scb) ⟨cd2.head, head_mem⟩ present ht
    have next_facts : next.facts =
        cd2.head.facts ∪ (trg.val.mapped_head[disj.val]'(by
          rw [PreTrigger.length_mapped_head]
          exact disj.isLt)).toSet :=
      cd2.facts_next next_eq
    by_cases hactive : mapped.val.active (skel.last fin).core
    · let new_facts : FactSet sig :=
        (skel.last fin).core ∪ (mapped.val.mapped_head[disj.val]'(by
          rw [PreTrigger.length_mapped_head]
          exact disj.isLt)).toSet
      have last_finite : (skel.last fin).core.finite := by
        apply ChaseDerivationSkeleton.output_finite_of_mem_of_head_finite
          CoreChaseNode.out_sub_in _ ⟨skel.last fin, skel.last_mem fin⟩
        change skel.head.core.finite
        rw [hhead]
        exact kb.db.toFactSet.property.left
      have new_finite : new_facts.finite :=
        Set.union_finite_of_both_finite last_finite (List.finite_toSet _)
      obtain ⟨core, core_weak, core_sub⟩ := new_facts.exists_weak_core_for_set_of_finite new_finite
      let new : CoreChaseNode kb.rules := {
        facts := new_facts
        origin := some ⟨mapped, disj⟩
        facts_contain_origin_result := by
          intro result result_mem f f_mem
          simp only [Option.mem_def, Option.some.injEq] at result_mem
          subst result
          exact Or.inr f_mem
        core := core
        isWeakCore := core_weak
        homSubset := core_sub
      }
      have new_succ : CoreChaseNode.coreChaseNodeInstance.succ (skel.last fin) new := by
        exact ⟨rfl, rfl⟩
      obtain ⟨extended, extended_fin, extended_head, extended_last, extended_steps⟩ :=
        appendActiveCoreNode skel fin hsteps new new_succ ⟨_, rfl, hactive⟩
      have hom_into_new : h.isHomomorphism cd2.head.facts new_facts :=
        ⟨hh.left, fun f hf => Or.inl (hh.right f hf)⟩
      have head_satisfied : mapped.val.satisfied_for_disj new_facts disj.val disj.isLt := by
        apply PreTrigger.satisfied_for_disj_of_mapped_head_contained
        intro f hf
        exact Or.inr hf
      obtain ⟨extend, extend_hom⟩ :=
        existsHomomorphismOfSatisfiedMappedHead hom_into_new trg.val disj.val disj.isLt hsrc
          original_fresh head_satisfied
      obtain ⟨h_to_core, hom_to_core⟩ := core_sub.right
      refine ⟨extended, extended_fin, extended_head.trans hhead, extended_steps, h_to_core ∘ extend, ?_⟩
      rw [extended_last]
      apply GroundTermMapping.isHomomorphism_compose extend h_to_core _ new_facts _
      · rw [next_facts]
        exact extend_hom
      · exact hom_to_core
    · have mapped_satisfied : mapped.val.satisfied (skel.last fin).core := by
        apply Classical.byContradiction
        intro not_satisfied
        exact hactive ⟨mapped_loaded, not_satisfied⟩
      obtain ⟨i, hi, head_satisfied⟩ := mapped_satisfied
      have one_head : mapped.val.rule.head.length = 1 := by
        change trg.val.rule.head.length = 1
        have det := kb_det trg.val.rule trg.property
        simpa only [Rule.isDeterministic, decide_eq_true_eq] using det
      have disj_bound : disj.val < mapped.val.rule.head.length := disj.isLt
      have same_head : i = disj.val := by omega
      subst i
      obtain ⟨extend, extend_hom⟩ :=
        existsHomomorphismOfSatisfiedMappedHead hh trg.val disj.val disj.isLt hsrc
          original_fresh head_satisfied
      refine ⟨skel, fin, hhead, hsteps, extend, ?_⟩
      rw [next_facts]
      exact extend_hom

/-- Transfer modelhood across an isomorphism when the reverse homomorphism
ensures that every constant of the target also occurs in the source. -/
private theorem modelsKbOfIsomorphicModel
    {A B : FactSet sig} {h back : GroundTermMapping sig}
    (iso : h.isIsomorphism A B) (hom_back : back.isHomomorphism B A)
    (model : B.modelsKb kb) : A.modelsKb kb := by
  classical
  let inv : GroundTermMapping sig := fun t =>
    if ht : t ∈ B.terms then Classical.choose (iso.right.right.right t ht) else t
  have inv_spec {t : GroundTerm sig} (ht : t ∈ B.terms) :
      inv t ∈ A.terms ∧ h (inv t) = t := by
    simpa only [inv, ht, ↓reduceDIte] using Classical.choose_spec (iso.right.right.right t ht)
  have inv_hom : inv.isHomomorphism B A := by
    constructor
    · intro c
      by_cases hc : GroundTerm.const c ∈ B.terms
      · have spec := inv_spec hc
        have source_const : GroundTerm.const c ∈ A.terms := by
          apply FactSet.terms_subset_of_subset hom_back.right
          rw [GroundTermMapping.terms_applyFactSet, Set.mem_map]
          exact ⟨_, hc, hom_back.left⟩
        exact iso.right.right.left _ _ spec.left source_const (spec.right.trans iso.left.left.symm)
      · simp [inv, hc]
    · intro f hf
      obtain ⟨b, hb, rfl⟩ := GroundTermMapping.mem_applyFactSet.mp hf
      apply Classical.byContradiction
      intro absent
      refine iso.right.left _ ?_ absent ?_
      · intro t ht
        simp only [GroundTermMapping.applyFact, TermMapping.apply_generalized_atom, List.mem_map] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        exact (inv_spec (show u ∈ B.terms from ⟨b, hb, hu⟩)).left
      · have eq : h.applyFact (inv.applyFact b) = b := by
          unfold GroundTermMapping.applyFact
          rw [← TermMapping.apply_generalized_atom_compose']
          apply TermMapping.apply_generalized_atom_eq_self_of_id_on_terms
          intro t ht
          exact (inv_spec (show t ∈ B.terms from ⟨b, hb, ht⟩)).right
        rw [eq]
        exact hb
  have map_conj {X Y : FactSet sig} {f : GroundTermMapping sig}
      (hom : f.isHomomorphism X Y) (s : GroundSubstitution sig)
      (conj : FunctionFreeConjunction sig) (sub : (s.apply_function_free_conj conj).toSet ⊆ X) :
      (GroundSubstitution.apply_function_free_conj (f ∘ s) conj).toSet ⊆ Y := by
    rw [GroundSubstitution.apply_function_free_conj_compose_of_isIdOnConstants s f hom.left,
      Function.comp_apply, ← TermMapping.apply_generalized_atom_set_toSet]
    exact Set.subset_trans (f.apply_generalized_atom_set_subset_of_subset _ _ sub) hom.right
  constructor
  · intro f hf
    have fixed : inv.applyFact f = f :=
      GroundTermMapping.applyFact_eq_self_of_isIdOnConstants_of_isFunctionFree inv_hom.left
        (kb.db.toFactSet.property.right f hf)
    apply inv_hom.right
    exact GroundTermMapping.mem_applyFactSet.mpr ⟨f, model.left f hf, fixed.symm⟩
  · intro r hr s loaded
    obtain ⟨i, hi, witnesses, frontier, head⟩ :=
      model.right r hr (h ∘ s) (map_conj iso.left s r.body loaded)
    refine ⟨i, hi, inv ∘ witnesses, ?_, map_conj inv_hom witnesses _ head⟩
    intro v hv
    change inv (witnesses v) = s v
    rw [frontier v hv]
    have in_A : s v ∈ A.terms := by
      let trg : PreTrigger sig := ⟨r, s⟩
      apply FactSet.terms_subset_of_subset (show trg.loaded A from loaded)
      rw [FactSet.mem_terms_toSet, PreTrigger.mem_terms_mapped_body_iff]
      exact Or.inr ⟨v, r.frontier_subset_vars_body hv, rfl⟩
    have in_B : h (s v) ∈ B.terms := by
      apply FactSet.terms_subset_of_subset iso.left.right
      rw [GroundTermMapping.terms_applyFactSet, Set.mem_map]
      exact ⟨s v, in_A, rfl⟩
    exact iso.right.right.left _ _ (inv_spec in_B).left in_A (inv_spec in_B).right

/-- The last core of an active finite prefix maps into any model of the knowledge base. -/
theorem existsHomLastCoreToC
    (kb_det : kb.isDeterministic)
    (skel : ChaseDerivationSkeleton (CoreChaseNode kb.rules)
      (RestrictedObsolescence sig) kb.rules) (fin : skel.terminates)
    (hhead : skel.head = initialNode kb)
    (hsteps : ∀ suffix, suffix <:+ skel → ∀ next ∈ suffix.next,
      ∃ orig ∈ next.origin, orig.fst.val.active suffix.head.core)
    {C : FactSet sig} (hmodel : C.modelsKb kb) :
    ∃ h : GroundTermMapping sig, h.isHomomorphism (skel.last fin).core C := by
  sorry

/-- If a node of a regular chase admits a weak core that models the knowledge base,
then there is a terminating core chase branch for deterministic rules. -/
theorem existsTerminatingCoreChaseBranchOfModelCore
    (kb_det : kb.isDeterministic)
    (scb : RegularChaseBranch (RestrictedObsolescence sig) kb)
    {m : Nat} {node : RegularChaseNode (RestrictedObsolescence sig) kb.rules}
    (hnode : scb.branch.get? m = some node)
    {C : FactSet sig}
    (hC : C.isWeakCore ∧ C.homSubset node.facts)
    (hmodel : C.modelsKb kb) :
    ∃ ccb : CoreChaseBranch kb, ccb.terminates := by
  have node_mem : node ∈ scb.toChaseDerivation :=
    ChaseDerivation.mem_iff.mpr ⟨m, hnode⟩
  obtain ⟨skel, fin, hhead, hsteps, h, hh⟩ :=
    existsCoreChasePrefixOfRegularNode kb_det scb ⟨node, node_mem⟩
  have hom_C_last : h.isHomomorphism C (skel.last fin).core := by
    refine ⟨hh.left, Set.subset_trans ?_ hh.right⟩
    exact h.apply_generalized_atom_set_subset_of_subset _ _ hC.right.left
  obtain ⟨back, hom_last_C⟩ := existsHomLastCoreToC kb_det skel fin hhead hsteps hmodel
  have C_finite : C.finite :=
    Set.finite_of_subset_finite (scb.facts_finite_of_mem ⟨node, node_mem⟩) hC.right.left
  have C_strong : C.isStrongCore := C.isStrongCore_of_isWeakCore_of_finite hC.left C_finite
  obtain ⟨iso, iso_is_isomorphism⟩ :=
    FactSet.every_weakCore_isomorphic_to_strongCore_of_hom_both_ways
      C C_strong (skel.last fin).core (skel.last fin).isWeakCore h back hom_C_last hom_last_C
  have last_model : (skel.last fin).core.modelsKb kb :=
    modelsKbOfIsomorphicModel iso_is_isomorphism hom_C_last hmodel

  let nodes := skel.branch.toList_of_finite fin
  have nodes_nonempty : nodes ≠ [] := by
    have mem : skel.last fin ∈ nodes :=
      PossiblyInfiniteList.mem_toList_of_finite.mpr (skel.last_mem fin)
    intro empty
    simp [empty] at mem
  have last_at : nodes[nodes.length - 1]? = some (skel.last fin) := by
    rw [← List.getLast?_eq_getElem?, List.getLast?_eq_some_getLast nodes_nonempty]
    rfl
  let last_branch := PossiblyInfiniteList.from_list [skel.last fin]
  have last_suffix : last_branch <:+ skel.branch := by
    apply PossiblyInfiniteList.IsSuffix_iff.mpr
    refine ⟨nodes.length - 1, ?_⟩
    apply PossiblyInfiniteList.ext
    intro i
    rw [PossiblyInfiniteList.get?_drop, ← PossiblyInfiniteList.getElem?_toList_of_finite (fin := fin)]
    change nodes[nodes.length - 1 + i]? = last_branch.get? i
    rw [PossiblyInfiniteList.get?_from_list]
    cases i with
    | zero => simpa using last_at
    | succ i =>
      have pos := List.length_pos_iff.mpr nodes_nonempty
      rw [List.getElem?_eq_none (by omega)]
      simp
  let last_skel := skel.derivation_for_branch_suffix last_branch last_suffix
    (by simp [last_branch, PossiblyInfiniteList.head_eq])
  let ccb : CoreChaseBranch kb := {
    toChaseDerivation := {
      toChaseDerivationSkeleton := skel
      triggers_active := hsteps
      fairness := by
        intro trg
        refine ⟨last_skel, last_suffix, ?_⟩
        intro node mem
        have eq : node = skel.last fin := by
          change node ∈ last_branch at mem
          obtain ⟨i, hi⟩ := PossiblyInfiniteList.mem_iff.mp mem
          cases i with
          | zero => simpa [last_branch] using hi.symm
          | succ i => simp [last_branch] at hi
        change ¬ trg.val.active node.core
        rw [eq]
        exact trg.not_active_of_modelsKb last_model
    }
    database_first := by
      change skel.head.facts = kb.db.toFactSet.val ∧
        skel.head.core = kb.db.toFactSet.val ∧ skel.head.origin = none
      rw [hhead]
      exact ⟨rfl, rfl, rfl⟩
  }
  exact ⟨ccb, fin⟩

theorem existsTerminatingCoreChaseBranchIfExistsTerminatingChaseBranch
    (kb_det : kb.isDeterministic)
    (scb : RegularChaseBranch (RestrictedObsolescence sig) kb)
    (scb_term : scb.terminates) :
    ∃ ccb : CoreChaseBranch kb, ccb.terminates := by
  let node := scb.last scb_term
  have node_mem := scb.last_mem scb_term
  obtain ⟨m, hm⟩ := ChaseDerivationSkeleton.mem_iff.mp node_mem
  have node_finite := scb.facts_finite_of_mem ⟨node, node_mem⟩
  have result_eq : scb.result = node.facts :=
    RegularChaseDerivationSkeleton.result_eq_facts_last scb_term
  have node_model : node.facts.modelsKb kb := by
    rw [← result_eq]
    exact scb.result_models_kb
  obtain ⟨C, hC⟩ := node.facts.exists_weak_core_for_set_of_finite node_finite
  have C_finite := Set.finite_of_subset_finite node_finite hC.right.left
  have C_model := FactSet.strong_core_of_model_is_model node.facts node_model C hC.right
    (C.isStrongCore_of_isWeakCore_of_finite hC.left C_finite)
  exact existsTerminatingCoreChaseBranchOfModelCore kb_det scb hm hC C_model

theorem existsChaseBranchOfKb (kb : KnowledgeBase sig) :
    Nonempty (RegularChaseBranch (RestrictedObsolescence sig) kb) := by
  sorry

public theorem exTerminatingCoreChaseBranchIfExFiniteUniversalModel (kb_det : kb.isDeterministic) :
    (∃ (fs : FactSet sig), fs.finite ∧ fs.universallyModelsKb kb) → ∃ (ccb : CoreChaseBranch kb), ccb.terminates := by

  intro ⟨M, ⟨M_fin, M_umod⟩⟩
  rcases M_fin with ⟨M_list, _, M_eq⟩

  rcases existsChaseBranchOfKb kb with ⟨scb⟩

  by_cases scb_term : scb.terminates
  . exact existsTerminatingCoreChaseBranchIfExistsTerminatingChaseBranch kb_det scb scb_term

  -- R = B^{res}_ω
  let R := scb.result

  have R_umod : R.universallyModelsKb kb := scb.deterministicChaseBranchResultUniversallyModelsKb kb_det

  have hom_M_R : ∃ (h : GroundTermMapping sig), h.isHomomorphism M R := by
    rcases M_umod with ⟨M_umod_l, M_umod_r⟩
    specialize M_umod_r R RegularChaseBranch.result_models_kb
    exact M_umod_r

  have hom_R_M : ∃ (h : GroundTermMapping sig), h.isHomomorphism R M := by
    rcases R_umod with ⟨R_umod_l, R_umod_r⟩
    specialize R_umod_r M M_umod.left
    exact R_umod_r

  rcases hom_M_R with ⟨h_M_R, hom_M_R⟩
  rcases hom_R_M with ⟨h_R_M, hom_R_M⟩

  rcases RegularChaseDerivationSkeleton.facts_mem_some_node_of_mem_result (M_list.map h_M_R.applyFact) (by
    intro f f_mem; apply hom_M_R.right; rw [GroundTermMapping.mem_applyFactSet]
    rw [List.mem_toSet, List.mem_map] at f_mem; rcases f_mem with ⟨e, e_mem, f_eq⟩
    exists e; rw [← M_eq, f_eq]; exact ⟨e_mem, rfl⟩)
  with ⟨node, node_mem, M_sub_node⟩

  obtain ⟨m, hm⟩ := ChaseDerivationSkeleton.mem_iff.mp node_mem

  have node_finite := scb.facts_finite_of_mem ⟨node, node_mem⟩

  have hom_M_node : h_M_R.isHomomorphism M node.facts := by
    constructor; exact hom_M_R.left
    intro f f_mem
    apply M_sub_node
    rw [List.mem_toSet, List.mem_map]
    rw [GroundTermMapping.mem_applyFactSet] at f_mem; rcases f_mem with ⟨e, e_mem, f_eq⟩
    exists e; rw [M_eq, f_eq]; exact ⟨e_mem, rfl⟩

  have hom_node_M : h_R_M.isHomomorphism node.facts M := by
    constructor; exact hom_R_M.left
    intro f f_mem
    apply hom_R_M.right
    apply h_R_M.apply_generalized_atom_set_subset_of_subset _ _ (RegularChaseDerivationSkeleton.facts_node_subset_result node node_mem)
    exact f_mem

  rcases node.facts.exists_weak_core_for_set_of_finite node_finite with ⟨node_core, node_core_isCore⟩

  have node_core_model : node_core.modelsKb kb := by
    have core_homSubset_R : node_core.homSubset R := by
      constructor
      · exact Set.subset_trans node_core_isCore.right.left
          (RegularChaseDerivationSkeleton.facts_node_subset_result node node_mem)
      · rcases node_core_isCore.right.right with ⟨h_node_node_core, hom_node_node_core⟩
        refine ⟨h_node_node_core ∘ h_M_R ∘ h_R_M, ?_⟩
        apply GroundTermMapping.isHomomorphism_compose
        . apply GroundTermMapping.isHomomorphism_compose
          . exact hom_R_M
          . exact hom_M_node
        . exact hom_node_node_core
    have core_finite : node_core.finite :=
      Set.finite_of_subset_finite node_finite node_core_isCore.right.left
    exact FactSet.strong_core_of_model_is_model R R_umod.left node_core
      core_homSubset_R
      (node_core.isStrongCore_of_isWeakCore_of_finite node_core_isCore.left core_finite)

  exact existsTerminatingCoreChaseBranchOfModelCore kb_det scb hm node_core_isCore node_core_model

end CoreChaseBranch
