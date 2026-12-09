/-
Copyright 2026 Henrik Tscherny, Lukas Gerlach
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ExistentialRules.ChaseSequence.ChaseBranch
import ExistentialRules.ChaseSequence.Deterministic

import ExistentialRules.ChaseSequence.CoreChase.Basic
public import ExistentialRules.ChaseSequence.CoreChase.CoreChaseBranch
public import ExistentialRules.ChaseSequence.CoreChase.PeriodicCoreChase.PeriodicCoreChaseBranch

open CustomBasicDatastructures

/-!
# The Core Chase terminates if a finite universal model exists

In this file, we aim to show the result from the title.
THIS IS EXTREMELY PRELIMINARY. A lot of things are still open here.
-/

variable {sig : Signature} [DecidableEq sig.P] [DecidableEq sig.C] [DecidableEq sig.V]
variable {kb : KnowledgeBase sig}

theorem existsTermCoreChaseBranchOfTermPeriodicCoreChaseBranch (pccb : PeriodicCoreChaseBranch kb n) (pccb_term : pccb.terminates) (hlast_step : (pccb.last pccb_term).step = n) :
    ∃ (ccb : CoreChaseBranch kb), ccb.terminates := by
  let last := pccb.last pccb_term
  have last_core : last.output.isWeakCore :=
    pccb.toPeriodicCoreChaseDerivationSkeleton.last_core pccb_term hlast_step
  have last_mem : last ∈ pccb.toChaseDerivationSkeleton :=
    pccb.last_mem pccb_term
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
  have last_model : last.output.modelsKb kb :=
    pccb.result_models_kb pccb_term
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
def initialCoreChaseBranch {kb : KnowledgeBase sig}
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
theorem initialCoreChaseBranch_terminates {kb : KnowledgeBase sig}
    (db_model : kb.db.toFactSet.val.modelsKb kb) :
    (initialCoreChaseBranch db_model).terminates := PossiblyInfiniteList.finite_from_list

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

    exact ⟨initialCoreChaseBranch hdb,
      initialCoreChaseBranch_terminates hdb⟩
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

theorem existsChaseBranchOfKb (kb : KnowledgeBase sig) :
    Nonempty (RegularChaseBranch (RestrictedObsolescence sig) kb) := by
  sorry

public theorem exTerminatingCoreChaseBranchIfExFiniteUniversalModel  (kb_det : kb.isDeterministic) :
    (∃ (fs : FactSet sig), fs.finite ∧ fs.universallyModelsKb kb) → ∃ (ccb : CoreChaseBranch kb), ccb.terminates := by

  /-
  ccb : A_0 → A_1 → A_2 .....
  scb : B_1 → B_2 → B_3 .....
              B_n
  -/

  intro ⟨M, ⟨M_fin, M_umod⟩⟩
  rcases M_fin with ⟨M_list, _, M_eq⟩

  rcases existsChaseBranchOfKb kb with ⟨scb⟩

  by_cases scb_term : scb.terminates
  . exact existsTerminatingCoreChaseBranchIfExistsTerminatingChaseBranch scb scb_term

  have scb_non_term : ¬ scb.terminates := scb_term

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

  -- When this `node` is the first node of the chase we
  -- cannot construct a pccb from this. As scb does not
  -- terminate we take the following node in this case.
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

  obtain ⟨pccb, pccb_term, pnode, pnode_at, pnode_output⟩ :=
    periodicCoreChaseBranchFromPrefixRegularChaseBranch scb k hchosen hk chosen_core chosen_core_isCore chosen_core_model

  exact existsTermCoreChaseBranchOfTermPeriodicCoreChaseBranch pccb pccb_term pnode

end CoreChaseBranch
