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

namespace CoreChaseBranch

variable {kb : KnowledgeBase sig}

/-! The initial core chase node contains exactly the database. --/
/-! def initialNode (kb : KnowledgeBase sig) : CoreChaseNode kb.rules where
  facts := kb.db.toFactSet
  origin := none
  facts_contain_origin_result := by
    intro orig h
    simp at h
  core := kb.db.toFactSet
  isWeakCore := kb.db.isWeakCore
  homSubset := FactSet.homSubset_refl

/-- Form the next core node from a trigger, a chosen head, and a finite current core.
The trigger still needs to be proved active when this node is used in a chase branch. -/
noncomputable def nextCoreNode
    (prev : CoreChaseNode kb.rules)
    (trg : RTrigger (RestrictedObsolescence sig) kb.rules)
    (i : Fin trg.val.rule.head.length)
    (prev_fin : prev.core.finite) : CoreChaseNode kb.rules := by
  let newFacts : FactSet sig := prev.core ∪ (trg.val.mapped_head[i.val]).toSet
  have newFacts_fin : newFacts.finite := by
    apply Set.union_finite_of_both_finite prev_fin
    exact List.finite_toSet (trg.val.mapped_head[i.val])
  let wc := Classical.choose (newFacts.exists_weak_core_for_set_of_finite newFacts_fin)
  have wc_props := Classical.choose_spec (newFacts.exists_weak_core_for_set_of_finite newFacts_fin)
  exact {
    facts := newFacts
    origin := some ⟨trg, i⟩
    facts_contain_origin_result := by
      intro orig orig_mem
      simp only [Option.mem_def, Option.some_inj] at orig_mem
      subst orig
      intro f h
      exact Or.inr h
    core := wc
    isWeakCore := wc_props.left
    homSubset := wc_props.right
  }

/-- The node built above has the successor relation required by a chase skeleton. -/
theorem nextCoreNode_succ
    (prev : CoreChaseNode kb.rules)
    (trg : RTrigger (RestrictedObsolescence sig) kb.rules)
    (i : Fin trg.val.rule.head.length)
    (prev_fin : prev.core.finite) :
    CoreChaseNode.coreChaseNodeInstance.succ prev (nextCoreNode prev trg i prev_fin) := by
  unfold ChaseNode.succ
  change ∃ h : (nextCoreNode prev trg i prev_fin).origin.isSome,
    (nextCoreNode prev trg i prev_fin).facts =
      prev.core ∪ (CoreChaseNode.coreChaseNodeInstance.origin_result (nextCoreNode prev trg i prev_fin) h).toSet
  refine ⟨by simp [nextCoreNode], ?_⟩
  rfl--/

theorem exTerminatingCoreChaseBranchIfExTerminatingChaseBranch (scb : RegularChaseBranch (RestrictedObsolescence sig) kb) (scb_term : scb.terminates) :
    ∃ (ccb : CoreChaseBranch kb), ccb.terminates := by
  -- the idea would be to build the core chase branch directly from the restricted chase branch by dropping the nodes whose triggers are no longer active after core computation; the construction is not trivial though
  let R := scb.result
  have R_fin : R.finite := (scb.terminates_iff_result_finite).mp scb_term
  rcases R_fin with ⟨R_list, _, R_eq⟩

  rcases RegularChaseDerivationSkeleton.facts_mem_some_node_of_mem_result (R_list) (by
    change R_list.toSet ⊆ R; intro f f_mem; rw [List.mem_toSet] at f_mem; exact (R_eq f).mp f_mem)
  with ⟨last, last_mem, R_list_sub_last⟩

  have R_last_eq : last.facts = R := by
    apply Set.ext; intro e
    have R_list_R_eq : R_list.toSet = R := by
      apply Set.ext
      intro e
      simpa [List.mem_toSet] using (R_eq e)
    constructor
    . have last_sub_R : last.facts ⊆ R := by
        exact RegularChaseDerivationSkeleton.facts_node_subset_result last last_mem
      apply Set.mem_of_subset_of_mem; exact last_sub_R
    . have R_sub_last : R ⊆ last.facts := by rwa [← R_list_R_eq]
      apply Set.mem_of_subset_of_mem; exact R_sub_last

  obtain ⟨m, hm⟩ := ChaseDerivationSkeleton.mem_iff.mp last_mem

  have R_mod : R.modelsKb kb := scb.result_models_kb
  let sourceNodes := scb.branch.toList_of_finite scb_term
  have sourceNodes_ne_nil : sourceNodes ≠ [] := by
    intro h
    have branch_empty : scb.branch = PossiblyInfiniteList.empty :=
      (PossiblyInfiniteList.toList_of_finite_empty_iff (l := scb.branch) (fin := scb_term)).mp h
    have hhead : scb.branch.head.isSome := scb.isSome_head
    simp [branch_empty] at hhead

  -- by_cases
  -- let start : CoreChaseNode kb.rules := initialNode kb
  sorry

theorem existsNonTerminatingChaseBranchIfExistsNonTerminatingCoreChaseBranch (ccb : CoreChaseBranch kb) (ccb_term : ¬ ccb.terminates) :
    ∃ (scb : RegularChaseBranch (RestrictedObsolescence sig) kb), ¬ scb.terminates := by


  sorry


end CoreChaseBranch

structure PeriodicCoreChaseNode (rules : RuleSet sig) (n : Nat) where
  facts : FactSet sig
  origin : Option ((trg : RTrigger (RestrictedObsolescence sig) rules) × Fin trg.val.rule.head.length)
  facts_contain_origin_result : ∀ orig ∈ origin, orig.fst.val.mapped_head[orig.snd.val].toSet ⊆ facts
  step : Nat
  output : FactSet sig
  -- NOTE: maybe this should only be a homSubset in each "core" step
  homSubset : output.homSubset facts
  isWeakCore : (0 < step ∧ step % n = 0) → output.isWeakCore
  unchanged : (step = 0 ∨ step % n ≠ 0) → output = facts

namespace PeriodicCoreChaseNode

variable {rules : RuleSet sig} {n : Nat}
variable {kb : KnowledgeBase sig}

instance periodicCoreChaseNodeInstance :
    ChaseNode (PeriodicCoreChaseNode rules n) (RestrictedObsolescence sig) rules where
  ingoingFacts := PeriodicCoreChaseNode.facts
  outgoingFacts := PeriodicCoreChaseNode.output
  origin := PeriodicCoreChaseNode.origin
  facts_contain_origin_result := PeriodicCoreChaseNode.facts_contain_origin_result

-- NOTE: maybe not needed
-- theorem ingoingFacts_eq {n : Nat} {node : PeriodicCoreChaseNode rules n} : periodicCoreChaseNodeInstance.ingoingFacts node = node.facts := by rfl
-- theorem outgoingFacts_eq {n : Nat} {node : PeriodicCoreChaseNode rules n} : periodicCoreChaseNodeInstance.outgoingFacts node = node.output := by rfl

end PeriodicCoreChaseNode

-- NOTE: maybe not needed
-- abbrev PeriodicCoreChaseDerivation (rules : RuleSet sig) (n : Nat) := ChaseDerivation (PeriodicCoreChaseNode rules n) (RestrictedObsolescence sig) rules
structure PeriodicCoreChaseBranch (kb : KnowledgeBase sig) (n : Nat)
    extends ChaseBranch (PeriodicCoreChaseNode kb.rules n)
      (RestrictedObsolescence sig) kb where
  period_pos : 0 < n
  initial_step : toChaseBranch.head.step = 0
  step_succ :
    ∀ b2, b2 <:+ toChaseBranch.branch →
      ∀ before ∈ b2.head, ∀ after ∈ b2.tail.head,
        after.step = before.step + 1

def FactSet.Isomorphic (A B : FactSet sig) : Prop :=
  ∃ h : GroundTermMapping sig,
    h.isHomomorphism A B ∧
    h.strong A.terms A B ∧
    Function.injectiveSet h A.terms ∧
    Function.surjectiveSet h A.terms B.terms

theorem existsCoreChaseBranchOfPeriodicCoreChaseBranch_iso
    {kb : KnowledgeBase sig} (n : Nat)
    (pccb : PeriodicCoreChaseBranch kb n) :
    ∃ ccb : CoreChaseBranch kb,
      ∀ (k : Nat) (pnode : PeriodicCoreChaseNode kb.rules n),
        pccb.branch.get? (k * n) = some pnode →
        ∃ (j : Nat) (cnode : CoreChaseNode kb.rules),
          ccb.branch.get? j = some cnode ∧
          pnode.output.Isomorphic cnode.core := by
  sorry

namespace PeriodicCoreChaseNode

def fromRegularUnchanged {rules : RuleSet sig} (n step : Nat)
    (node : RegularChaseNode (RestrictedObsolescence sig) rules)
    (hordinary : step = 0 ∨ step % n ≠ 0) :
    PeriodicCoreChaseNode rules n where
  facts := node.facts
  origin := node.origin
  facts_contain_origin_result := node.facts_contain_origin_result
  step := step
  output := node.facts
  homSubset := FactSet.homSubset_refl
  isWeakCore := by
    intro ⟨hpos, hmod⟩
    rcases hordinary with hzero | hne
    · exact False.elim ((Nat.ne_of_gt hpos) hzero)
    · exact False.elim (hne hmod)
  unchanged := by intro _; rfl

def fromRegularCore {rules : RuleSet sig} (n step : Nat)
    (node : RegularChaseNode (RestrictedObsolescence sig) rules)
    (hcore : 0 < step ∧ step % n = 0)
    (core : FactSet sig) (wc : core.isWeakCore)
    (hs : core.homSubset node.facts) :
    PeriodicCoreChaseNode rules n where
  facts := node.facts
  origin := node.origin
  facts_contain_origin_result := node.facts_contain_origin_result
  step := step
  output := core
  homSubset := hs
  isWeakCore := by intro _; exact wc
  unchanged := by
    intro hordinary
    rcases hordinary with hzero | hne
    · exact False.elim ((Nat.ne_of_gt hcore.left) hzero)
    · exact False.elim (hne hcore.right)

end PeriodicCoreChaseNode

private theorem notActiveOfModel {kb : KnowledgeBase sig} {C : FactSet sig} (hmodel : C.modelsKb kb) :
    ∀ trg : RTrigger (RestrictedObsolescence sig) kb.rules,
      ¬ trg.val.active C := by
  intro trg hactive
  apply hactive.right
  change trg.val.satisfied C
  exact hmodel.right trg.val.rule trg.property trg.val.subs hactive.left

theorem periodicCoreChaseBranchFromPrefixRegularChaseBranch
    {kb : KnowledgeBase sig}
    (scb : RegularChaseBranch (RestrictedObsolescence sig) kb)
    {node : RegularChaseNode (RestrictedObsolescence sig) kb.rules}
    (m : Nat) (hm : scb.branch.get? m = some node) (hm_pos : 0 < m)
    (C : FactSet sig) (hcore : C.isWeakCore ∧ C.homSubset node.facts)
    (hmodel : C.modelsKb kb) :
    ∃ pccb : PeriodicCoreChaseBranch kb m,
      pccb.terminates ∧
      ∃ pnode : PeriodicCoreChaseNode kb.rules m,
        pccb.branch.get? m = some pnode ∧ pnode.output = C := by

  let lastNode : PeriodicCoreChaseNode kb.rules m :=
    PeriodicCoreChaseNode.fromRegularCore m m node ⟨hm_pos, Nat.mod_self m⟩ C hcore.1 hcore.2

  have some_of_le_m (i : Nat) (hi : i ≤ m) : (scb.branch.get? i).isSome := by
    have hne : scb.branch.get? i ≠ none := by
      intro hnone
      have := scb.branch.get?_eq_none_of_le_of_eq_none hnone m hi
      simp [hm] at this
    exact Option.isSome_iff_ne_none.mpr hne

  let sourceAt (i : Fin m) : RegularChaseNode (RestrictedObsolescence sig) kb.rules :=
    (scb.branch.get? i.val).get (some_of_le_m i.val (Nat.le_of_lt i.isLt))
  let preNodes : List (PeriodicCoreChaseNode kb.rules m) :=
    List.ofFn (fun i : Fin m =>
      PeriodicCoreChaseNode.fromRegularUnchanged m i.val (sourceAt i) (by
        by_cases hzero : i.val = 0
        · exact Or.inl hzero
        · right
          simpa [Nat.mod_eq_of_lt i.isLt]))

  let pnodes := preNodes ++ [lastNode]
  let pbranch := PossiblyInfiniteList.from_list pnodes

  have source_at (i : Fin m) : scb.branch.get? i.val = some (sourceAt i) := by
    simp [sourceAt]

  have periodic_at (i : Fin m) : pbranch.get? i.val =
      some (PeriodicCoreChaseNode.fromRegularUnchanged m i.val (sourceAt i) (by
        by_cases hzero : i.val = 0
        · exact Or.inl hzero
        · right
          simpa [Nat.mod_eq_of_lt i.isLt] using hzero)) := by
    have hlen : i.val < preNodes.length := by simp [preNodes]
    simp [pbranch, pnodes, List.getElem?_append_left hlen, preNodes]
  have periodic_last : pbranch.get? m = some lastNode := by
    simp [pbranch, pnodes, preNodes]

  have step_at (i : Nat) (pn : PeriodicCoreChaseNode kb.rules m)
      (h : pbranch.get? i = some pn) : pn.step = i := by
    by_cases hi : i < m
    · have hlen : i < preNodes.length := by simpa [preNodes] using hi
      simp [pbranch, pnodes, List.getElem?_append_left hlen, preNodes, hi] at h
      cases h
      rfl
    · by_cases heq : i = m
      · subst i
        simp [periodic_last] at h
        subst pn
        rfl
      · have hgt : m + 1 ≤ i := by omega
        have hnone : pbranch.get? i = none := by
          simp [pbranch, pnodes, preNodes, hgt]
        rw [hnone] at h
        contradiction

  have root_eq : pbranch.get? 0 =
      some (PeriodicCoreChaseNode.fromRegularUnchanged m 0 scb.head (Or.inl rfl)) := by
    simp [pbranch, pnodes, preNodes, sourceAt,
      ChaseDerivationSkeleton.head, PossiblyInfiniteList.head_eq, hm_pos]

  have hlastSuffix : PossiblyInfiniteList.from_list [lastNode] <:+ pbranch := by
    apply PossiblyInfiniteList.IsSuffix_iff.mpr
    refine ⟨m, ?_⟩
    apply PossiblyInfiniteList.ext
    intro i
    rw [PossiblyInfiniteList.get?_drop]
    change (PossiblyInfiniteList.from_list pnodes).get? (m + i) =
      (PossiblyInfiniteList.from_list [lastNode]).get? i
    rw [PossiblyInfiniteList.get?_from_list, PossiblyInfiniteList.get?_from_list]
    rw [← List.getElem?_drop]
    simp [pnodes, preNodes]

  have hhead : pbranch.head.isSome := by
    simp [pbranch, pnodes, preNodes, PossiblyInfiniteList.head_eq]

  have source_succ_at (i : Nat)
      (r1 r2 : RegularChaseNode (RestrictedObsolescence sig) kb.rules)
      (h1 : scb.branch.get? i = some r1)
      (h2 : scb.branch.get? (i + 1) = some r2) :
      RegularChaseNode.regularChaseNodeInstance.succ r1 r2 := by
    apply scb.triggers_exist (scb.branch.drop i) (PossiblyInfiniteList.IsSuffix_drop i)
    . simpa using h1
    . simpa using h2

  have source_active_at (i : Nat)
      (r1 r2 : RegularChaseNode (RestrictedObsolescence sig) kb.rules)
      (h1 : scb.branch.get? i = some r1)
      (h2 : scb.branch.get? (i + 1) = some r2) :
      ∃ orig ∈ r2.origin, orig.fst.val.active r1.facts := by
    let cd2 := scb.toChaseDerivationSkeleton.derivation_for_branch_suffix
      (scb.branch.drop i) (PossiblyInfiniteList.IsSuffix_drop i)
      (by simp [PossiblyInfiniteList.head_drop, h1])
    have hsuf : cd2 <:+ scb.toChaseDerivationSkeleton :=
      PossiblyInfiniteList.IsSuffix_drop i
    have hnext : r2 ∈ cd2.next := by
      change r2 ∈ (scb.branch.drop i).tail.head
      simpa [PossiblyInfiniteList.tail_drop, PossiblyInfiniteList.head_drop,
        Option.mem_def] using h2
    obtain ⟨orig, hmem, hact⟩ := scb.triggers_active cd2 hsuf r2 hnext
    refine ⟨orig, hmem, ?_⟩
    change orig.fst.val.active cd2.head.facts at hact
    have hhead : cd2.head = r1 := by
      have hh : cd2.branch.head = some r1 := by
        change (scb.branch.drop i).head = some r1
        simpa [PossiblyInfiniteList.head_drop] using h1
      exact Option.get_of_eq_some cd2.isSome_head hh
    simpa [hhead] using hact

  have htriggers :
      ∀ b2, b2 <:+ pbranch →
      ∀ before ∈ b2.head, ∀ after ∈ b2.tail.head,
        PeriodicCoreChaseNode.periodicCoreChaseNodeInstance.succ before after := by
    intro b2 hsuf before hbefore after hafter
    obtain ⟨i, hi⟩ := PossiblyInfiniteList.IsSuffix_iff.mp hsuf
    subst b2
    have hb : pbranch.get? i = some before := by
      simpa [PossiblyInfiniteList.head_drop, Option.mem_def] using hbefore
    have ha : pbranch.get? (i + 1) = some after := by
      simpa [PossiblyInfiniteList.tail_drop, PossiblyInfiniteList.head_drop,
        Option.mem_def] using hafter
    have ilt : i < m := by
      by_cases h : i < m
      · exact h
      · have hgt : m + 1 ≤ i + 1 := by omega
        have hmi : m ≤ i := Nat.le_of_not_gt h
        have hnone : pbranch.get? (i + 1) = none := by
          simp [pbranch, pnodes, preNodes, hmi]
        rw [hnone] at ha
        contradiction
    let fi : Fin m := ⟨i, ilt⟩
    have before_eq : before =
        PeriodicCoreChaseNode.fromRegularUnchanged m i (sourceAt fi) (by
          by_cases hzero : i = 0
          · exact Or.inl hzero
          · right
            simpa [Nat.mod_eq_of_lt ilt] using hzero) := by
      have h := hb.symm.trans (periodic_at fi)
      exact Option.some.inj h
    by_cases hin : i + 1 < m
    · let fj : Fin m := ⟨i + 1, hin⟩
      have after_eq : after =
          PeriodicCoreChaseNode.fromRegularUnchanged m (i + 1) (sourceAt fj) (by
            right
            have hnz : i + 1 ≠ 0 := by omega
            simp [Nat.mod_eq_of_lt hin]) := by
        exact Option.some.inj (ha.symm.trans (periodic_at fj))
      rw [before_eq, after_eq]
      have hs := source_succ_at i (sourceAt fi) (sourceAt fj)
        (source_at fi) (source_at fj)
      rcases hs with ⟨horig, heq⟩
      refine ⟨horig, ?_⟩
      change (sourceAt fj).facts = (sourceAt fi).facts ∪
        (((sourceAt fj).origin.get horig).fst.val.mapped_head[
          ((sourceAt fj).origin.get horig).snd.val]).toSet at heq
      change (sourceAt fj).facts = (sourceAt fi).facts ∪
        (((sourceAt fj).origin.get horig).fst.val.mapped_head[
          ((sourceAt fj).origin.get horig).snd.val]).toSet
      exact heq
    · have heq : i + 1 = m := by omega
      have after_eq : after = lastNode := by
        have hlast_i : pbranch.get? (i + 1) = some lastNode := by
          simpa only [heq] using periodic_last
        exact Option.some.inj (ha.symm.trans hlast_i)
      rw [before_eq, after_eq]
      have hs := source_succ_at i (sourceAt fi) node (source_at fi) (by simpa [heq] using hm)
      rcases hs with ⟨horig, heq_succ⟩
      refine ⟨horig, ?_⟩
      change node.facts = (sourceAt fi).facts ∪
        ((node.origin.get horig).fst.val.mapped_head[
          (node.origin.get horig).snd.val]).toSet at heq_succ
      change node.facts = (sourceAt fi).facts ∪
        ((node.origin.get horig).fst.val.mapped_head[
          (node.origin.get horig).snd.val]).toSet
      exact heq_succ

  let skel : ChaseDerivationSkeleton (PeriodicCoreChaseNode kb.rules m)
      (RestrictedObsolescence sig) kb.rules := {
    branch := pbranch
    isSome_head := hhead
    triggers_exist := htriggers
  }
  let pccb : PeriodicCoreChaseBranch kb m := {
    toChaseBranch := {
      toChaseDerivation := {
        toChaseDerivationSkeleton := skel
        triggers_active := by
          intro cd2 hsuf next hnext
          obtain ⟨i, hi⟩ := ChaseDerivationSkeleton.IsSuffix_iff.mp hsuf
          have hb : pbranch.get? i = some cd2.head := by
            rw [← PossiblyInfiniteList.head_drop, hi]
            exact (Option.some_get cd2.isSome_head).symm
          have ha : pbranch.get? (i + 1) = some next := by
            change next ∈ cd2.branch.tail.head at hnext
            rw [← hi] at hnext
            simpa [PossiblyInfiniteList.tail_drop, PossiblyInfiniteList.head_drop,
              Option.mem_def] using hnext
          have ilt : i < m := by
            by_cases h : i < m
            · exact h
            · have hmi : m ≤ i := Nat.le_of_not_gt h
              have hnone : pbranch.get? (i + 1) = none := by
                simp [pbranch, pnodes, preNodes, hmi]
              rw [hnone] at ha
              contradiction
          let fi : Fin m := ⟨i, ilt⟩
          have before_eq : cd2.head =
              PeriodicCoreChaseNode.fromRegularUnchanged m i (sourceAt fi) (by
                by_cases hzero : i = 0
                · exact Or.inl hzero
                · right
                  simpa [Nat.mod_eq_of_lt ilt] using hzero) := by
            exact Option.some.inj (hb.symm.trans (periodic_at fi))
          by_cases hin : i + 1 < m
          · let fj : Fin m := ⟨i + 1, hin⟩
            have after_eq : next =
                PeriodicCoreChaseNode.fromRegularUnchanged m (i + 1) (sourceAt fj) (by
                  right
                  have hnz : i + 1 ≠ 0 := by omega
                  simp [Nat.mod_eq_of_lt hin]) := by
              exact Option.some.inj (ha.symm.trans (periodic_at fj))
            obtain ⟨orig, hmem, hact⟩ :=
              source_active_at i (sourceAt fi) (sourceAt fj) (source_at fi) (source_at fj)
            refine ⟨orig, ?_, ?_⟩
            · rw [after_eq]
              exact hmem
            · rw [before_eq]
              exact hact
          · have heq : i + 1 = m := by omega
            have after_eq : next = lastNode := by
              have hlast_i : pbranch.get? (i + 1) = some lastNode := by
                simpa only [heq] using periodic_last
              exact Option.some.inj (ha.symm.trans hlast_i)
            obtain ⟨orig, hmem, hact⟩ :=
              source_active_at i (sourceAt fi) node (source_at fi) (by simpa [heq] using hm)
            refine ⟨orig, ?_, ?_⟩
            · rw [after_eq]
              exact hmem
            · rw [before_eq]
              exact hact
        fairness := by
          intro trg
          let lastSkel := skel.derivation_for_branch_suffix
            (PossiblyInfiniteList.from_list [lastNode]) hlastSuffix
            (by simp [PossiblyInfiniteList.head_eq])
          refine ⟨lastSkel, hlastSuffix, ?_⟩
          intro pn hpn
          have heq : pn = lastNode := by
            change pn ∈ PossiblyInfiniteList.from_list [lastNode] at hpn
            rw [PossiblyInfiniteList.mem_iff] at hpn
            rcases hpn with ⟨i, hi⟩
            cases i with
            | zero => simpa using hi.symm
            | succ i => simp at hi
          subst pn
          change ¬ trg.val.active lastNode.output
          change ¬ trg.val.active C
          exact notActiveOfModel hmodel trg
      }
      database_first := by
        have hroot : pbranch.head.get hhead =
            PeriodicCoreChaseNode.fromRegularUnchanged m 0 scb.head (Or.inl rfl) := by
          have heq : pbranch.head = some
              (PeriodicCoreChaseNode.fromRegularUnchanged m 0 scb.head (Or.inl rfl)) := by
            simpa [PossiblyInfiniteList.head_eq] using root_eq
          simp [heq]
        change (pbranch.head.get hhead).facts = kb.db.toFactSet ∧
          (pbranch.head.get hhead).output = kb.db.toFactSet ∧
          (pbranch.head.get hhead).origin = none
        rw [hroot]
        simp only [PeriodicCoreChaseNode.fromRegularUnchanged]
        rcases scb.database_first with ⟨hf, _, ho⟩
        change scb.head.facts = kb.db.toFactSet at hf
        change scb.head.origin = none at ho
        exact ⟨hf, hf, ho⟩
    }
    period_pos := hm_pos
    initial_step := by
      apply step_at 0
      change pbranch.get? 0 = some (pbranch.head.get hhead)
      rw [← PossiblyInfiniteList.head_eq]
      exact (Option.some_get hhead).symm
    step_succ := by
      intro b2 hsuf before hbefore after hafter
      obtain ⟨i, hi⟩ := PossiblyInfiniteList.IsSuffix_iff.mp hsuf
      subst b2
      have hb : pbranch.get? i = some before := by
        simpa [PossiblyInfiniteList.head_drop, Option.mem_def] using hbefore
      have ha : pbranch.get? (i + 1) = some after := by
        simpa [PossiblyInfiniteList.tail_drop, PossiblyInfiniteList.head_drop,
          Option.mem_def] using hafter
      rw [step_at i before hb, step_at (i + 1) after ha]
  }
  refine ⟨pccb, ?_, ?_⟩
  change pbranch.finite
  exact PossiblyInfiniteList.finite_from_list
  refine ⟨lastNode, ?_, rfl⟩
  simpa [pccb, skel] using periodic_last

namespace CoreChaseBranch

variable {kb : KnowledgeBase sig}

public theorem exTerminatingCoreChaseBranchIfExFiniteUniversalModel (ccb : CoreChaseBranch kb) (kb_det : kb.isDeterministic) :
    (∃ (fs : FactSet sig), fs.finite ∧ fs.universallyModelsKb kb) → ccb.terminates := by

  /-
  ccb : A_0 → A_1 → A_2 .....
  scb : B_1 → B_2 → B_3 .....
              B_n
  -/

  intro ⟨M, ⟨M_fin, M_umod⟩⟩
  rcases M_fin with ⟨M_list, _, M_eq⟩

  apply Classical.byContradiction
  intro contra

  have ex_inf_scb := existsNonTerminatingChaseBranchIfExistsNonTerminatingCoreChaseBranch ccb contra
  rcases ex_inf_scb with ⟨scb, scb_non_term⟩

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

  have hchosen : ∃ (k: Nat) (n : RegularChaseNode (RestrictedObsolescence sig) kb.rules),
    0 < k ∧ scb.branch.get? k = some n ∧ (M_list.map h_M_R.applyFact).toSet ⊆ n.facts ∧ n ∈ scb.toChaseDerivationSkeleton := by
    have hindex1 : (scb.branch.get? 1).isSome := by
      apply Option.isSome_iff_ne_none.mpr; intro hnone; apply scb_non_term; exact ⟨1,hnone⟩

    obtain ⟨next, hnext⟩ := Option.isSome_iff_exists.mp hindex1
    have next_mem : next ∈ scb.toChaseDerivationSkeleton := by
      apply ChaseDerivationSkeleton.mem_iff.mpr; exact ⟨1,hnext⟩

    by_cases hzero : m = 0
    . exists 1, next
      constructor
      . omega
      constructor
      . exact hnext
      constructor
      . have node_sub_next : node.facts ⊆ next.facts := by
          subst hzero
          have node_eq_head : scb.head = node := by
            apply Option.get_of_eq_some scb.isSome_head
            simpa [PossiblyInfiniteList.head_eq] using hm
          rw [← node_eq_head]
          exact RegularChaseDerivationSkeleton.facts_node_subset_every_mem next next_mem
        apply Set.subset_trans (M_sub_node) (node_sub_next)
      . exact next_mem
    . exists m, node
      constructor
      . omega
      constructor
      . exact hm
      constructor
      . exact M_sub_node
      . exact node_mem

  obtain ⟨k, chosen, hk, hchosen, M_sub_chosen, chosen_mem⟩ := hchosen

  have chosen_finite := scb.facts_finite_of_mem ⟨chosen, chosen_mem⟩

  have hom_M_chosen : h_M_R.isHomomorphism M chosen.facts := by
    constructor; exact hom_M_R.left
    intro f f_mem
    apply M_sub_chosen
    rw [List.mem_toSet, List.mem_map]
    rw [GroundTermMapping.mem_applyFactSet] at f_mem; rcases f_mem with ⟨e, e_mem, f_eq⟩
    exists e; rw [M_eq, f_eq]; exact ⟨e_mem, rfl⟩

  have hom_chosen_M : h_R_M.isHomomorphism chosen.facts M := by
    constructor; exact hom_R_M.left
    intro f f_mem
    apply hom_R_M.right
    apply h_R_M.apply_generalized_atom_set_subset_of_subset _ _ (RegularChaseDerivationSkeleton.facts_node_subset_result chosen chosen_mem)
    exact f_mem


  rcases chosen.facts.exists_weak_core_for_set_of_finite chosen_finite with ⟨chosen_core, chosen_core_isCore⟩


  have chosen_core_model : chosen_core.modelsKb kb := by
    have core_homSubset_R : chosen_core.homSubset R := by
      constructor
      · exact Set.subset_trans chosen_core_isCore.right.left
          (RegularChaseDerivationSkeleton.facts_node_subset_result chosen chosen_mem)
      · rcases chosen_core_isCore.right.right with ⟨h_chosen_chosen_core, hom_chosen_chosen_core⟩
        refine ⟨h_chosen_chosen_core ∘ h_M_R ∘ h_R_M, ?_⟩
        apply GroundTermMapping.isHomomorphism_compose
        . apply GroundTermMapping.isHomomorphism_compose
          . exact hom_R_M
          . exact hom_M_chosen
        . exact hom_chosen_chosen_core
    have core_finite : chosen_core.finite :=
      Set.finite_of_subset_finite chosen_finite chosen_core_isCore.right.left
    exact FactSet.strong_core_of_model_is_model R R_umod.left chosen_core
      core_homSubset_R
      (chosen_core.isStrongCore_of_isWeakCore_of_finite chosen_core_isCore.left core_finite)

  by_cases k_zero : k = 0
  . exact (Nat.ne_of_gt hk) k_zero
  · have k_pos : 0 < k := by omega
    obtain ⟨pccb, pccb_term, pnode, pnode_at, pnode_output⟩ :=
      periodicCoreChaseBranchFromPrefixRegularChaseBranch scb k hchosen k_pos chosen_core chosen_core_isCore chosen_core_model
    -- The periodic branch now stops after m trigger applications with output node_core.
    -- The remaining proof must relate it to the given core chase branch ccb.
    sorry


end CoreChaseBranch
