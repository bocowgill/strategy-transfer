module

public import ChessPerfectPlay.StrategyTransfer.Composition
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# What the local rank measures

`Within G c d x` requires a win within d individual edges. This counts moves,
not proof nodes. The mixed certificate measures the number of strict edges
between two advances in its safety coordinate. That distinction leads to a
sharp, quantitative criterion, even if the games admit draws.
-/

namespace StrategyTransfer

universe u v w

variable {X : Type u} {Y : Type v} {M : Type w}
variable {A : Arena X} {B : Arena Y} {a b : Bool} {x : X} {y : Y}
variable {d t n i : ℕ}

theorem Advance.dual {P : X → Prop} (live : ∃ z, A.step x z) (h : ¬ Advance A a P x) :
    Advance A (!a) (fun z ↦ ¬ P z) x := by
  classical
  by_cases ht : A.turn x = a
  · exact .inr ⟨by simp [ht], live, fun z e p ↦ h (.inl ⟨ht, z, e, p⟩)⟩
  refine .inl ⟨Bool.eq_not_of_ne ht, ?_⟩
  by_contra bad
  exact h (.inr ⟨ht, live, fun y e ↦ Classical.byContradiction (fun q ↦ bad ⟨y, e, q⟩)⟩)

/-- Finite time to force a win against all choices. -/
def Within (G : Arena X) (c : Bool) : ℕ → X → Prop
  | 0, z => G.won c z
  | d+1, z => G.won c z ∨ Advance G c (Within G c d) z

theorem Within.terminal (w : A.won a x) : Within A a d x := by
  cases d with
  | zero => exact w
  | succ => exact Or.inl w

theorem Within.step (h : Advance A a (Within A a d) x) : Within A a (d+1) x :=
  Or.inr h

theorem Within.force (h : Within A a d x) : Force A a x := by
  induction d generalizing x with
  | zero => exact .terminal h
  | succ d ih =>
    rcases h with win | ⟨turn, z, e, w⟩ | ⟨turn, live, all⟩
    · exact .terminal win
    · exact .own turn e (ih w)
    exact .other turn live (fun z e ↦ ih (all z e))

theorem Within.mono (h : Within A a d x) (le : d ≤ t) : Within A a t x := by
  induction d generalizing x t with
  | zero => exact .terminal h
  | succ d ih =>
    cases t with
    | zero => omega
    | succ t =>
      rcases h with win | step
      · exact .terminal win
      exact .step (step.mono fun _ w ↦ ih w (Nat.le_of_succ_le_succ le))

theorem Within.advance_of_fails (h : ¬ Within A a (d+1) x) {P : X → Prop}
    (step : Advance A a P x) : ∃ z, P z ∧ ¬ Within A a d z := by
  classical
  by_contra every
  exact h (.step (step.mono fun z f ↦ Classical.byContradiction fun q ↦ every ⟨z, f, q⟩))

/-- A delay of d means that no opposing win takes strictly fewer than d moves. -/
def Delays (G : Arena X) (c : Bool) : ℕ → X → Prop
  | 0, _ => True
  | d+1, z => ¬ Within G (!c) d z

theorem Delays.of_min (h : ∀ j, Within A (!a) j x → d ≤ j) : Delays A a d x := by
  cases d with
  | zero => trivial
  | succ t => exact fun bad ↦ (Nat.not_succ_le_self _) (h t bad)

theorem Delays.advance (h : Delays A a (d+1) x) :
    TerminalGoal A a false x ∨ Advance A a (Delays A a d) x := by
  classical
  by_cases live : ∃ z, A.step x z
  · right
    by_contra bad
    have opp := Advance.dual live bad
    cases d with
    | zero =>
      obtain ⟨z, e⟩ := opp.live
      by_cases ht : A.turn x = a
      · exact bad (.inl ⟨ht, z, e, trivial⟩)
      exact bad (.inr ⟨ht, live, fun _ _ ↦ trivial⟩)
    | succ t =>
      apply h
      apply Within.step
      exact opp.mono fun _ h' ↦ not_not.mp h'
  exact .inl ⟨live, fun w ↦ h (Within.terminal w)⟩

/-- Bounded time follows from any external descent clock for the whole arena. -/
theorem Force.within_of_rank (h : Force A a x) (r : X → ℕ)
    (drops : ∀ {s t}, A.step s t → r t < r s) : Within A a (r x) x := by
  induction h with
  | terminal w => exact .terminal w
  | @own x z turn e _ ih =>
    have step : Within A a (r z + 1) x := .step (.inl ⟨turn, _, e, ih⟩)
    exact step.mono (drops e)
  | @other x turn live _ ih =>
    obtain ⟨z, e⟩ := live
    have pos := drops e
    have step : Within A a (r x - 1 + 1) x := by
      refine .step (.inr ⟨turn, ⟨_, e⟩, fun w edge ↦ (ih w edge).mono ?_⟩)
      have := drops edge
      omega
    exact step.mono (by omega)

variable {R : M → X → Y → Prop} {r : M → X → Y → ℕ} {m : M}

/-- A cap counts consecutive strict steps. The current residual rank i can
be smaller than the cap, and each later weak move can restore up to n. -/
theorem TransferCertificate.time (cert : TransferCertificate A B a b true false R r)
    (cap : ∀ m x y, R m x y → r m x y ≤ n) (h : R m x y) (w : Within B (!b) t y) :
    Within A a (r m x y + n*t) x := by
  suffices result : ∀ t i m x y, r m x y = i → R m x y → Within B (!b) t y →
      Within A a (i+n*t) x from result _ _ m x y rfl h w
  intro t
  induction t using Nat.strongRecOn with
  | ind t prev =>
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro m x y hi hR attack
      rcases cert m x y hR with term | term | step | step
      · exact .terminal term.2
      · exact (term.goal attack.force).elim
      · have pos : 0 < i := by
          have any : ∃ z, ∃ m', R m' z y ∧ (true = true → r m' z y < r m x y) := by
            rcases step with ⟨_, z, _, hz⟩ | ⟨_, ⟨z, e⟩, all⟩
            · exact ⟨z, hz⟩
            exact ⟨z, all z e⟩
          obtain ⟨z, m', _, lt⟩ := any
          exact Nat.zero_lt_of_lt (hi ▸ lt rfl)
        have one : Within A a (i-1+n*t+1) x := by
          apply Within.step
          apply step.mono
          rintro z ⟨m', mem, less⟩
          have lt : r m' z y < i := hi ▸ less rfl
          exact (ih _ lt m' z y rfl mem attack).mono (by omega)
        exact one.mono (by omega)
      · cases t with
        | zero =>
          obtain ⟨_, e⟩ := step.live
          exact (B.won_terminal attack e).elim
        | succ t =>
          rcases attack with won | go
          · obtain ⟨_, e⟩ := step.live
            exact (B.won_terminal won e).elim
          obtain ⟨z, _, ⟨m', h', _⟩, hwin⟩ := step.common_child go
          have le := cap m' x z h'
          exact (prev t (Nat.lt_succ_self _) _ m' x z rfl h' hwin).mono
            (by rw [Nat.mul_succ]; omega)

end StrategyTransfer
