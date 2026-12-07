/-
Copyright 2026 Henrik Tscherny, Lukas Gerlach
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ExistentialRules.ChaseSequence.CoreChase.PeriodicCoreChase.PeriodicCoreChaseDerivation
public import ExistentialRules.ChaseSequence.ChaseBranch

/-!
# Periodic Core Chase Branches
-/

open CustomBasicDatastructures

public section

variable {sig : Signature} [DecidableEq sig.P] [DecidableEq sig.C] [DecidableEq sig.V]

variable {kb : KnowledgeBase sig}

/-- A periodic core chase branch starting at step zero on the database. -/
structure PeriodicCoreChaseBranch (kb : KnowledgeBase sig) (n : Nat)
    extends ChaseBranch (PeriodicCoreChaseNode kb.rules n)
      (RestrictedObsolescence sig) kb,
      PeriodicCoreChaseDerivation kb.rules n where
  initial_step : toChaseBranch.head.step = 0

namespace PeriodicCoreChaseBranch

section FinitenessOfFactSets

/-- Each fact set in the periodic core chase branch is finite. -/
theorem facts_finite_of_mem {pccb : PeriodicCoreChaseBranch kb n} (node : pccb.Node) : node.val.facts.finite := by
  apply PeriodicCoreChaseDerivation.facts_finite_of_mem_of_head_finite
    (pccd := pccb.toPeriodicCoreChaseDerivation)
  rw [← pccb.head.ingoingFacts_eq, pccb.database_first.left]
  exact kb.db.toFactSet.property.left

/- Each output in the chase is finite. -/
theorem output_finite_of_mem {pccb : PeriodicCoreChaseBranch kb n} (node : pccb.Node) : node.val.output.finite := by
  apply Set.finite_of_subset_finite (pccb.facts_finite_of_mem node) node.val.homSubset.left

/-- If the last step completes a period, its output is a strong core. -/
theorem last_strong_core {pccb : PeriodicCoreChaseBranch kb n}
    (term : pccb.terminates) (last_step : (pccb.last term).step = n) :
    (pccb.last term).output.isStrongCore := by
  apply (pccb.last term).output.isStrongCore_of_isWeakCore_of_finite
  . exact pccb.toPeriodicCoreChaseDerivationSkeleton.last_core term last_step
  . exact output_finite_of_mem ⟨pccb.last term, pccb.last_mem term⟩

end FinitenessOfFactSets

section Result

-- TODO: make it more compact by outsourcing
/-- The database is a subset of each node since the database only contains constants which can never be remapped by homomorphisms. -/
theorem db_mem_of_mem {pccb : PeriodicCoreChaseBranch kb n} (node : pccb.Node) : kb.db.toFactSet.val ⊆ node.val.output := by
  induction node using pccb.mem_rec with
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

theorem result_models_kb {kb : KnowledgeBase sig } {pccb : PeriodicCoreChaseBranch kb n} (term : pccb.terminates) : (pccb.result term).modelsKb kb := by
  constructor
  . exact pccb.db_mem_of_mem ⟨pccb.last term, pccb.last_mem term⟩
  . exact PeriodicCoreChaseDerivation.result_models_rules term

end Result

end PeriodicCoreChaseBranch

/-- Build a terminating periodic core chase branch from a regular chase prefix and
a weak core model of its final node. -/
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
          exact trg.not_active_of_modelsKb hmodel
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
