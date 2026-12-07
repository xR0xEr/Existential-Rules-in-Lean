/-
Copyright 2026 Henrik Tscherny, Lukas Gerlach
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ExistentialRules.ChaseSequence.CoreChase.PeriodicCoreChase.PeriodicCoreChaseSkeleton

/-!
# Periodic Core Chase Derivations
-/

open CustomBasicDatastructures

public section

variable {sig : Signature} [DecidableEq sig.P] [DecidableEq sig.C] [DecidableEq sig.V]

/-- A fair periodic core chase derivation with active triggers. -/
structure PeriodicCoreChaseDerivation (rules : RuleSet sig) (n : Nat)
    extends ChaseDerivation (PeriodicCoreChaseNode rules n)
      (RestrictedObsolescence sig) rules,
      PeriodicCoreChaseDerivationSkeleton rules n

section FinitenessOfFactSets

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

end FinitenessOfFactSets

namespace PeriodicCoreChaseDerivation

variable {rules : RuleSet sig} {n : Nat}

section Result

/-- The output of the last node of a terminating periodic core chase derivation. -/
abbrev result (pccd : PeriodicCoreChaseDerivation rules n) (term : pccd.terminates) : FactSet sig :=
  (pccd.last term).output

/-- The result is a model of all rules. This is true because otherwise, there would be an active trigger on the result. But we already know that no trigger can be active on the last node of a terminating chase derivation. -/
@[grind <-]
theorem result_models_rules {pccd : PeriodicCoreChaseDerivation rules n} (term : pccd.terminates) : (pccd.result term).modelsRules rules := by
  intro r r_mem subs subs_loaded
  let trg : Trigger (RestrictedObsolescence sig) := ⟨r, subs⟩
  have trg_loaded : trg.loaded (pccd.result term) := subs_loaded
  apply (RestrictedObsolescence sig).cond_implies_trg_is_satisfied (trg := trg)
  apply Classical.byContradiction; intro contra
  apply pccd.trg_inactive_for_last term ⟨trg, r_mem⟩
  constructor
  . rw [PeriodicCoreChaseNode.outgoingFacts_eq]; exact trg_loaded
  . rw [PeriodicCoreChaseNode.outgoingFacts_eq]; exact contra

end Result

end PeriodicCoreChaseDerivation
