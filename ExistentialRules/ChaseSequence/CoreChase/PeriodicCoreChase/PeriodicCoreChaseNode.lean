/-
Copyright 2026 Henrik Tscherny, Lukas Gerlach
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ExistentialRules.ChaseSequence.CoreChase.Basic
public import ExistentialRules.ChaseSequence.CoreChase.CoreChaseNode

/-!
# Periodic Core Chase Nodes
-/

open CustomBasicDatastructures

public section

variable {sig : Signature} [DecidableEq sig.P] [DecidableEq sig.C] [DecidableEq sig.V]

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

/-- The `PeriodicCoreChaseNode` has the `ChaseNode.out_sub_in` property. -/
theorem out_sub_in : periodicCoreChaseNodeInstance.out_sub_in (N := PeriodicCoreChaseNode rules n) := by
  intro node f; rw [ingoingFacts_eq, outgoingFacts_eq]; exact node.homSubset.left f

@[expose]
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

@[expose]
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
