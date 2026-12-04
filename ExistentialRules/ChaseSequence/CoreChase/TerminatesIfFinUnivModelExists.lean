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

instance periodicCoreChaseNodeInstance :
    ChaseNode (PeriodicCoreChaseNode rules n) (RestrictedObsolescence sig) rules where
  ingoingFacts := PeriodicCoreChaseNode.facts
  outgoingFacts := PeriodicCoreChaseNode.output
  origin := PeriodicCoreChaseNode.origin
  facts_contain_origin_result := PeriodicCoreChaseNode.facts_contain_origin_result

theorem ingoingFacts_eq {n : Nat} {node : PeriodicCoreChaseNode rules n} : periodicCoreChaseNodeInstance.ingoingFacts node = node.facts := by rfl
theorem outgoingFacts_eq {n : Nat} {node : PeriodicCoreChaseNode rules n} : periodicCoreChaseNodeInstance.outgoingFacts node = node.output := by rfl

/-- The `CoreChaseNode` has the `ChaseNode.out_sub_in` property. -/
theorem out_sub_in : periodicCoreChaseNodeInstance.out_sub_in (N := PeriodicCoreChaseNode rules n) := by
  intro node f; rw [ingoingFacts_eq, outgoingFacts_eq]; exact node.homSubset.left f

end PeriodicCoreChaseNode

/-- A periodic core chase skeleton with a positive period and consecutive step numbers. -/
structure PeriodicCoreChaseDerivationSkeleton (rules : RuleSet sig) (n : Nat)
    extends ChaseDerivationSkeleton (PeriodicCoreChaseNode rules n)
      (RestrictedObsolescence sig) rules where
  period_pos : 0 < n
  step_succ :
    ∀ b2, b2 <:+ toChaseDerivationSkeleton.branch →
      ∀ before ∈ b2.head, ∀ after ∈ b2.tail.head,
        after.step = before.step + 1

/-- A fair periodic core chase derivation with active triggers. -/
structure PeriodicCoreChaseDerivation (rules : RuleSet sig) (n : Nat)
    extends ChaseDerivation (PeriodicCoreChaseNode rules n)
      (RestrictedObsolescence sig) rules,
      PeriodicCoreChaseDerivationSkeleton rules n

/-- A periodic core chase branch starting at step zero on the database. -/
structure PeriodicCoreChaseBranch (kb : KnowledgeBase sig) (n : Nat)
    extends ChaseBranch (PeriodicCoreChaseNode kb.rules n)
      (RestrictedObsolescence sig) kb,
      PeriodicCoreChaseDerivation kb.rules n where
  initial_step : toChaseBranch.head.step = 0

namespace PeriodicCoreChaseDerivationSkeleton

variable {rules : RuleSet sig} {n : Nat}

/-- The last output is a weak core if a terminating skeleton ends at its period. -/
theorem last_core {pccds : PeriodicCoreChaseDerivationSkeleton rules n}
    (term : pccds.terminates) (last_step : (pccds.last term).step = n) :
    (pccds.last term).output.isWeakCore := by
  apply (pccds.last term).isWeakCore
  rw [last_step]
  exact ⟨pccds.period_pos, Nat.mod_self n⟩

end PeriodicCoreChaseDerivationSkeleton

section FinitenessOfFactSets

/-!
## Finiteness of FactSets in the Periodic Core Chase

If the initial fact set of a periodic core chase derivation is finite, then the
ingoing facts of every node are finite. A periodic core chase branch starts
with the finite database.
-/

namespace PeriodicCoreChaseDerivation

variable {rules : RuleSet sig} {n : Nat}

/-- If the initial facts are finite, then the facts of every node are finite. -/
theorem facts_finite_of_mem_of_head_finite
    {pccd : PeriodicCoreChaseDerivation rules n}
    (head_fin : pccd.head.facts.finite) (node : pccd.Node) :
    node.val.facts.finite := by
  exact ChaseDerivationSkeleton.facts_finite_of_mem_of_head_finite
    PeriodicCoreChaseNode.out_sub_in head_fin node

-- NOTE: NOT REALLY NEEDED YET
/-- If the initial output is finite, then the outputs of every node are finite. -/
theorem output_finite_of_mem_of_head_finite
    {pccd : PeriodicCoreChaseDerivation rules n}
    (head_fin : pccd.head.output.finite) (node : pccd.Node) :
    node.val.output.finite := by
  exact ChaseDerivationSkeleton.output_finite_of_mem_of_head_finite
    PeriodicCoreChaseNode.out_sub_in head_fin node

end PeriodicCoreChaseDerivation

namespace PeriodicCoreChaseBranch

/-- Each fact set in the periodic core chase branch is finite. -/
theorem facts_finite_of_mem {pccb : PeriodicCoreChaseBranch kb n} (node : pccb.Node) : node.val.facts.finite := by
  apply PeriodicCoreChaseDerivation.facts_finite_of_mem_of_head_finite
    (pccd := pccb.toPeriodicCoreChaseDerivation)
  rw [← pccb.head.ingoingFacts_eq, pccb.database_first.left]
  exact kb.db.toFactSet.property.left

/- Each output in the chase is finite. -/
theorem output_finite_of_mem {pccb : PeriodicCoreChaseBranch kb n} (node : pccb.Node) : node.val.output.finite := by
  apply Set.finite_of_subset_finite (pccb.facts_finite_of_mem node) node.val.homSubset.left

theorem last_strong_core {pccb : PeriodicCoreChaseBranch kb n}
    (term : pccb.terminates) (last_step : (pccb.last term).step = n) :
    (pccb.last term).output.isStrongCore := by
  apply (pccb.last term).output.isStrongCore_of_isWeakCore_of_finite
  . exact pccb.toPeriodicCoreChaseDerivationSkeleton.last_core term last_step
  . exact output_finite_of_mem ⟨pccb.last term, pccb.last_mem term⟩

end PeriodicCoreChaseBranch

end FinitenessOfFactSets


theorem existsTermCoreChaseBranchOfTermPeriodicCoreChaseBranch (pccb : PeriodicCoreChaseBranch kb n) (pccb_term : pccb.terminates) (hlast_step : (pccb.last pccb_term).step = n) :
    ∃ (ccb : CoreChaseBranch kb), ccb.terminates := by
  let last := pccb.last pccb_term
  have last_core : last.output.isWeakCore :=
    pccb.toPeriodicCoreChaseDerivationSkeleton.last_core pccb_term hlast_step
  have last_mem : last ∈ pccb.toChaseDerivationSkeleton :=
    pccb.last_mem pccb_term
  -- have facts_finite_of_mem (node : pccb.toChaseDerivationSkeleton.Node) :
  --     node.val.facts.finite := pccb.
    -- induction node using ChaseDerivationSkeleton.mem_rec with
    -- | head =>
    --     change pccb.head.facts.finite
    --     have hdb := pccb.database_first.left
    --     change pccb.head.facts = kb.db.toFactSet.val at hdb
    --     rw [hdb]
    --     exact kb.db.toFactSet.property.left
    -- | step cd2 suffix ih next next_mem =>
    --     change (PeriodicCoreChaseNode.periodicCoreChaseNodeInstance.ingoingFacts next).finite
    --     rw [cd2.facts_next next_mem]
    --     apply Set.union_finite_of_both_finite
    --     · exact Set.finite_of_subset_finite ih cd2.head.homSubset.left
    --     · exact List.finite_toSet _
  have last_facts_finite : last.facts.finite :=
    pccb.facts_finite_of_mem ⟨last, last_mem⟩
  have last_output_finite : last.output.finite :=
    pccb.output_finite_of_mem ⟨last, last_mem⟩
  have last_strong_core : last.output.isStrongCore :=
    last.output.isStrongCore_of_isWeakCore_of_finite
      last_core last_output_finite
  have last_models_rules : last.output.modelsRules kb.rules := by
    intro r r_mem subs subs_loaded
    let trg : Trigger (RestrictedObsolescence sig) := ⟨r, subs⟩
    have trg_loaded : trg.loaded last.output := subs_loaded
    apply (RestrictedObsolescence sig).cond_implies_trg_is_satisfied (trg := trg)
    apply Classical.byContradiction
    intro contra
    have hinactive := pccb.trg_inactive_for_last pccb_term ⟨trg, r_mem⟩
    exact hinactive ⟨trg_loaded, contra⟩
  have db_mem_of_mem (node : pccb.toChaseDerivationSkeleton.Node) :
      kb.db.toFactSet.val ⊆ node.val.output := by
    induction node using ChaseDerivationSkeleton.mem_rec with
    | head =>
        have hdb := pccb.database_first.right.left
        change pccb.head.output = kb.db.toFactSet.val at hdb
        rw [hdb]
        exact Set.subset_refl
    | step cd2 suffix ih next next_mem =>
        intro f f_mem
        obtain ⟨h, h_hom⟩ := next.homSubset.right
        have f_in_facts : f ∈ next.facts := by
          change f ∈ PeriodicCoreChaseNode.periodicCoreChaseNodeInstance.ingoingFacts next
          rw [cd2.facts_next next_mem]
          exact Or.inl (ih f f_mem)
        apply h_hom.right
        rw [GroundTermMapping.mem_applyFactSet]
        refine ⟨f, f_in_facts, ?_⟩
        apply Eq.symm
        apply h.applyFact_eq_self_of_isIdOnConstants_of_isFunctionFree
        · exact h_hom.left
        · exact kb.db.toFactSet.property.right f f_mem
  have last_model : last.output.modelsKb kb :=
    ⟨db_mem_of_mem ⟨last, last_mem⟩, last_models_rules⟩
  -- It remains to construct finitely many valid core chase steps ending in a model.
  -- Such an intermediate sequence need not be fair until its final node is reached.
  sorry

-- theorem existsCoreChaseBranchOfPeriodicCoreChaseBranch_iso
--     {kb : KnowledgeBase sig} (n : Nat)
--     (pccb : PeriodicCoreChaseBranch kb n) :
--     ∃ ccb : CoreChaseBranch kb,
--       ∀ (k : Nat) (pnode : PeriodicCoreChaseNode kb.rules n),
--         pccb.branch.get? (k * n) = some pnode →
--         ∃ (j : Nat) (cnode : CoreChaseNode kb.rules) (iso : GroundTermMapping sig),
--           iso.isIsomorphism pnode.output cnode.core ∧
--           ccb.branch.get? j = some cnode := by
--   sorry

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

-- NOTE: MAYBE DEF AND NO THEOREM?
theorem periodicCoreChaseBranchFromPrefixRegularChaseBranch
    {kb : KnowledgeBase sig}
    (scb : RegularChaseBranch (RestrictedObsolescence sig) kb)
    {node : RegularChaseNode (RestrictedObsolescence sig) kb.rules}
    (m : Nat) (hm : scb.branch.get? m = some node) (hm_pos : 0 < m)
    (C : FactSet sig) (hcore : C.isWeakCore ∧ C.homSubset node.facts)
    (hmodel : C.modelsKb kb) :
    ∃ pccb : PeriodicCoreChaseBranch kb m,
      ∃ pccb_term : pccb.terminates,
        (pccb.last pccb_term).step = m ∧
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
  have pccb_term : pccb.terminates := by
    change pbranch.finite
    exact PossiblyInfiniteList.finite_from_list
  have pccb_last_step : (pccb.last pccb_term).step = m := by
    have last_eq : pccb.last pccb_term = lastNode := by
      change (pbranch.toList_of_finite pccb_term).getLast _ = lastNode
      simp [pbranch, pnodes]
    rw [last_eq]
    rfl
  refine ⟨pccb, pccb_term, pccb_last_step, lastNode, ?_, rfl⟩
  simpa [pccb, skel] using periodic_last

namespace CoreChaseBranch

-- Form the next core node from a trigger, a chosen head, and a finite current core.
-- The trigger still needs to be proved active when this node is used in a chase branch. -/
-- noncomputable def nextCoreNode
--     (prev : CoreChaseNode kb.rules)
--     (trg : RTrigger (RestrictedObsolescence sig) kb.rules)
--     (i : Fin trg.val.rule.head.length)
--     (prev_fin : prev.core.finite) : CoreChaseNode kb.rules := by
--   let newFacts : FactSet sig := prev.core ∪ (trg.val.mapped_head[i.val]).toSet
--   have newFacts_fin : newFacts.finite := by
--     apply Set.union_finite_of_both_finite prev_fin
--     exact List.finite_toSet (trg.val.mapped_head[i.val])
--   let wc := Classical.choose (newFacts.exists_weak_core_for_set_of_finite newFacts_fin)
--   have wc_props := Classical.choose_spec (newFacts.exists_weak_core_for_set_of_finite newFacts_fin)
--   exact {
--     facts := newFacts
--     origin := some ⟨trg, i⟩
--     facts_contain_origin_result := by
--       intro orig orig_mem
--       simp only [Option.mem_def, Option.some_inj] at orig_mem
--       subst orig
--       intro f h
--       exact Or.inr h
--     core := wc
--     isWeakCore := wc_props.left
--     homSubset := wc_props.right
--   }

-- The node built above has the successor relation required by a chase skeleton. -/
-- theorem nextCoreNode_succ
--     (prev : CoreChaseNode kb.rules)
--     (trg : RTrigger (RestrictedObsolescence sig) kb.rules)
--     (i : Fin trg.val.rule.head.length)
--     (prev_fin : prev.core.finite) :
--     CoreChaseNode.coreChaseNodeInstance.succ prev (nextCoreNode prev trg i prev_fin) := by
--   unfold ChaseNode.succ
--   change ∃ h : (nextCoreNode prev trg i prev_fin).origin.isSome,
--     (nextCoreNode prev trg i prev_fin).facts =
--       prev.core ∪ (CoreChaseNode.coreChaseNodeInstance.origin_result (nextCoreNode prev trg i prev_fin) h).toSet
--   refine ⟨by simp [nextCoreNode], ?_⟩
--   rfl

/-- The initial core chase node contains exactly the database. --/
def initialNode (kb : KnowledgeBase sig) : CoreChaseNode kb.rules where
  facts := kb.db.toFactSet
  origin := none
  facts_contain_origin_result := by
    intro orig h
    simp at h
  core := kb.db.toFactSet
  isWeakCore := kb.db.isWeakCore
  homSubset := FactSet.homSubset_refl

/-- If the database already models the knowledge base, the initial node alone is a core chase branch. -/
def initialCoreChaseBranch (kb : KnowledgeBase sig)
    (db_model : kb.db.toFactSet.val.modelsKb kb) : CoreChaseBranch kb := by
  let start := initialNode kb
  let branch := PossiblyInfiniteList.from_list [start]
  have hhead : branch.head.isSome := by
    simp [branch, PossiblyInfiniteList.head_eq]
  have no_next_of_suffix (b2 : PossiblyInfiniteList (CoreChaseNode kb.rules))
      (hsuf : b2 <:+ branch) : b2.tail.head = none := by
    obtain ⟨i, hi⟩ := PossiblyInfiniteList.IsSuffix_iff.mp hsuf
    rw [← hi, PossiblyInfiniteList.tail_drop, PossiblyInfiniteList.head_drop]
    simp [branch]
  have only_start : ∀ node ∈ branch, node = start := by
    intro node hnode
    obtain ⟨i, hi⟩ := PossiblyInfiniteList.mem_iff.mp hnode
    cases i with
    | zero => simpa [branch] using hi.symm
    | succ i => simp [branch] at hi
  let skel : ChaseDerivationSkeleton (CoreChaseNode kb.rules)
      (RestrictedObsolescence sig) kb.rules := {
    branch := branch
    isSome_head := hhead
    triggers_exist := by
      intro b2 hsuf before hbefore after hafter
      rw [no_next_of_suffix b2 hsuf] at hafter
      simp at hafter
  }
  exact {
    toChaseDerivation := {
      toChaseDerivationSkeleton := skel
      triggers_active := by
        intro cd2 hsuf next hnext
        have hnone : cd2.next = none := no_next_of_suffix cd2.branch hsuf
        rw [hnone] at hnext
        simp at hnext
      fairness := by
        intro trg
        refine ⟨skel, PossiblyInfiniteList.IsSuffix_refl, ?_⟩
        intro node hnode
        have heq : node = start := only_start node hnode
        subst node
        change ¬ trg.val.active kb.db.toFactSet
        intro hactive
        apply hactive.right
        change trg.val.satisfied kb.db.toFactSet
        exact db_model.right trg.val.rule trg.property trg.val.subs hactive.left
    }
    database_first := by
      have hroot : branch.head.get hhead = start := by
        simp [branch, PossiblyInfiniteList.head_eq]
      change (branch.head.get hhead).facts = kb.db.toFactSet ∧
        (branch.head.get hhead).core = kb.db.toFactSet ∧
        (branch.head.get hhead).origin = none
      rw [hroot]
      exact ⟨rfl, rfl, rfl⟩
  }

/-- The branch consisting only of the initial node terminates. -/
theorem initialCoreChaseBranch_terminates (kb : KnowledgeBase sig)
    (db_model : kb.db.toFactSet.val.modelsKb kb) :
    (initialCoreChaseBranch kb db_model).terminates := PossiblyInfiniteList.finite_from_list

theorem existsTerminatingCoreChaseBranchIfExistsTerminatingChaseBranch (scb : RegularChaseBranch (RestrictedObsolescence sig) kb) (scb_term : scb.terminates) :
    ∃ (ccb : CoreChaseBranch kb), ccb.terminates := by
  -- the idea would be to build the core chase branch directly from the restricted chase branch by dropping the nodes whose triggers are no longer active after core computation; the construction is not trivial though
  let R := scb.result
  have R_fin : R.finite := (scb.terminates_iff_result_finite).mp scb_term
  rcases R_fin with ⟨R_list, _, R_eq⟩

  let last := scb.last scb_term
  have last_mem : last ∈ scb.toChaseDerivationSkeleton :=
    scb.last_mem scb_term
  have R_last_eq : last.facts = R :=
    (RegularChaseDerivationSkeleton.result_eq_facts_last scb_term).symm

  obtain ⟨m, hm⟩ := ChaseDerivationSkeleton.mem_iff.mp last_mem

  have R_mod : R.modelsKb kb := scb.result_models_kb

  by_cases m_zero : m = 0
  . subst m
    have hlast : scb.head = last := by
      change scb.branch.head.get scb.isSome_head = last
      simp [PossiblyInfiniteList.head_eq, hm]

    have hdb : kb.db.toFactSet.val.modelsKb kb := by
      have hdb_eq : kb.db.toFactSet.val = R := by
        calc
          kb.db.toFactSet.val = scb.head.facts := scb.database_first.left.symm
          _ = last.facts := by rw [hlast]
          _ = R := R_last_eq
      rw [hdb_eq]
      exact R_mod

    exact ⟨initialCoreChaseBranch kb hdb,
      initialCoreChaseBranch_terminates kb hdb⟩
  . have m_gt_zero : m > 0 := by omega

    have last_fin : last.facts.finite :=
      scb.facts_finite_of_mem ⟨last, last_mem⟩
    obtain ⟨C, hC⟩ :=
      last.facts.exists_weak_core_for_set_of_finite last_fin

    have C_model : C.modelsKb kb := by
      apply FactSet.strong_core_of_model_is_model R R_mod C
      · simpa [R_last_eq] using hC.right
      · apply C.isStrongCore_of_isWeakCore_of_finite hC.left
        exact Set.finite_of_subset_finite last_fin hC.right.left

    obtain ⟨pccb, pccb_term, pccb_last_step, _, _, _⟩ :=
      periodicCoreChaseBranchFromPrefixRegularChaseBranch
        scb m hm m_gt_zero C hC C_model
    exact existsTermCoreChaseBranchOfTermPeriodicCoreChaseBranch
      pccb pccb_term pccb_last_step

theorem existsNonTerminatingChaseBranchIfExistsNonTerminatingCoreChaseBranch (ccb : CoreChaseBranch kb) (ccb_term : ¬ ccb.terminates) :
    ∃ (scb : RegularChaseBranch (RestrictedObsolescence sig) kb), ¬ scb.terminates := by
  sorry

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
