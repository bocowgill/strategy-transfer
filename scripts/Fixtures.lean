module

import Solution

/-! Small semantic controls. These check the draw and finite-deadline boundaries
of the theorem against actual arena semantics. -/

namespace StrategyTransfer.Fixtures

/-- Two alternating states which cycle indefinitely without a winner. -/
def loop : Arena Bool where
  turn x := x
  step x y := y = !x
  won _ _ := False
  won_terminal := by simp
  won_disjoint := by simp

theorem loop_no_win (c : Bool) (x : Bool) : ¬ Force loop c x := by
  intro h
  induction h with
  | terminal h => exact h
  | own _ _ _ ih => exact ih
  | other _ live _ ih =>
    obtain ⟨y, e⟩ := live
    exact ih y e

theorem loop_both_safe (x : Bool) : Safe loop true x ∧ Safe loop false x :=
  ⟨loop_no_win false x, loop_no_win true x⟩

/-- Unranked progress can keep cycling while neither board has a win. -/
theorem unranked_loop (x : Bool) : Advance loop true (fun _ => True) x := by
  cases x
  · exact .inr ⟨by decide, ⟨true, rfl⟩, fun _ _ => trivial⟩
  · exact .inl ⟨rfl, false, rfl, trivial⟩

theorem no_strict_loop_certificate (n : Nat) :
    ¬ Capped loop loop true true true true n true false := by
  intro h
  rcases strict_capped_iff.mp h with w | w
  · exact loop_no_win true true w.force
  · exact loop_no_win true false w.force

/-- The first opposing move selects an arbitrarily long finite countdown. -/
def branching : Arena (Option Nat) where
  turn x := x.isSome
  step x y := match x, y with
    | none, some _ => True
    | some n, some m => n = m + 1
    | _, none => False
  won c x := c = true ∧ x = some 0
  won_terminal := by
    rintro _ _ y ⟨_, rfl⟩
    cases y <;> simp
  won_disjoint := by rintro _ _ ⟨rfl, _⟩ ⟨h, _⟩; cases h

theorem countdown_duration (n d : Nat) :
    Within branching true d (some n) ↔ n ≤ d := by
  induction d generalizing n with
  | zero => simp [Within, branching]
  | succ d ih =>
    constructor
    · intro h
      rcases h with term | advance
      · obtain ⟨_, eq⟩ := term
        have hn : n = 0 := Option.some.inj eq
        subst n
        exact Nat.zero_le _
      rcases advance with ⟨_, z, edge, win⟩ | ⟨turn, _⟩
      · cases z with
        | none => exact edge.elim
        | some j =>
          have eq : n = j+1 := edge
          exact eq ▸ Nat.succ_le_succ ((ih j).mp win)
      · exact (turn rfl).elim
    · intro le
      cases n with
      | zero => exact .terminal ⟨rfl, rfl⟩
      | succ n =>
        exact .step (.inl ⟨rfl, some n, rfl, (ih n).mpr (Nat.le_of_succ_le_succ le)⟩)

theorem branching_win : Force branching true none := by
  refine .other (by decide) ⟨some 0, trivial⟩ ?_
  intro y edge
  cases y with
  | none => exact edge.elim
  | some n => exact ((countdown_duration n n).mpr le_rfl).force

theorem branching_no_deadline (t : Nat) : ¬ Within branching true t none := by
  cases t with
  | zero => simp [Within, branching]
  | succ t =>
    rintro (⟨_, eq⟩ | ⟨ht, _⟩ | ⟨_, _, every⟩)
    · cases eq
    · cases ht
    have too_long : Within branching true t (some (t+1)) := every _ trivial
    exact Nat.not_succ_le_self t ((countdown_duration _ _).mp too_long)

/-- Without the finite-deadline hypothesis, the implication on all deadlines
may hold vacuously, although there is no mixed transfer certificate. -/
theorem bounded_implication_not_enough (n : Nat) :
    (∀ t, Within branching true t none → Within loop true (n * (t+1)) true) ∧
    ¬ Capped loop branching true false true false n true none := by
  constructor
  · intro t h
    exact (branching_no_deadline t h).elim
  · rintro ⟨_, cert, _, here⟩
    rcases goal_or_goal cert here with win | safe
    · exact loop_no_win true true win
    · exact safe branching_win

/-- A concrete sharp instance: two caps 2 and 3 require cap 9. -/
example : ∃ b, Capped Clock.path Clock.path true b true true 2 9 2 ∧
    Capped Clock.path Clock.path (!b) true false true 3 2 9 ∧
    ∀ t, Capped Clock.path Clock.path true true true true t 9 9 ↔ 9 ≤ t := by
  simpa using Clock.sharp 2 3

#print axioms loop_no_win
#print axioms no_strict_loop_certificate
#print axioms bounded_implication_not_enough
end StrategyTransfer.Fixtures
