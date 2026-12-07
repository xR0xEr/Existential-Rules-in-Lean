/-
Copyright 2026 Henrik Tscherny, Lukas Gerlach
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ExistentialRules.ChaseSequence.CoreChase.PeriodicCoreChase.PeriodicCoreChaseNode
public import ExistentialRules.ChaseSequence.Termination.Basic

/-!
# Periodic Core Chase Skeletons
-/

open CustomBasicDatastructures

public section

variable {sig : Signature} [DecidableEq sig.P] [DecidableEq sig.C] [DecidableEq sig.V]

/-- A periodic core chase skeleton with a positive period and consecutive step numbers. -/
structure PeriodicCoreChaseDerivationSkeleton (rules : RuleSet sig) (n : Nat)
    extends ChaseDerivationSkeleton (PeriodicCoreChaseNode rules n)
      (RestrictedObsolescence sig) rules where
  period_pos : 0 < n
  step_succ :
    ∀ b2, b2 <:+ toChaseDerivationSkeleton.branch →
      ∀ before ∈ b2.head, ∀ after ∈ b2.tail.head,
        after.step = before.step + 1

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
