module

public import Mathlib

@[expose] public section

/-!
# Strategy transfer in a directed game arena

A win is a well-founded reachability guarantee. An infinite play or a terminal
position with neither winning label is a draw. A transfer certificate may advance
one coordinate at a time and change its controller mode after each transition.
A strict coordinate must decrease a supplied natural rank; a weak coordinate
need only exclude an opposing forced win.
-/

namespace StrategyTransfer

universe u v w

/-- An arena with two players and disjoint winning labels at terminal positions. -/
structure Arena (X : Type u) where
  turn : X → Bool
  step : X → X → Prop
  won : Bool → X → Prop
  won_terminal : ∀ {c x y}, won c x → ¬ step x y
  won_disjoint : ∀ {c x}, won c x → ¬ won (!c) x

variable {X : Type u} {Y : Type v} {M : Type w}

/-- Inductively generated forced victory, allowing arbitrarily branching games.
On an opposing turn, a legal continuation must exist. -/
inductive Force (G : Arena X) (c : Bool) : X → Prop where
  | terminal {x} : G.won c x → Force G c x
  | own {x y} : G.turn x = c → G.step x y → Force G c y → Force G c x
  | other {x} : G.turn x ≠ c → (∃ y, G.step x y) →
      (∀ y, G.step x y → Force G c y) → Force G c x

/-- Nonloss is the exclusion of an opposing forced victory. -/
def Safe (G : Arena X) (c : Bool) (x : X) : Prop := ¬ Force G (!c) x

/-- With `true` the threshold is victory, and with `false` it is nonloss. -/
def Goal (G : Arena X) (c k : Bool) (x : X) : Prop :=
  if k then Force G c x else Safe G c x

/-- A terminal position already meeting the selected threshold. -/
def TerminalGoal (G : Arena X) (c k : Bool) (x : X) : Prop :=
  (¬ ∃ y, G.step x y) ∧ (if k then G.won c x else ¬ G.won (!c) x)

/-- A local, nonterminal advance for player `c`, whose required successors
satisfy `P`. The existential choice on this player's turn and universal coverage
on the opposing turn have their usual game-theoretic meanings. -/
def Advance (G : Arena X) (c : Bool) (P : X → Prop) (x : X) : Prop :=
  (G.turn x = c ∧ ∃ y, G.step x y ∧ P y) ∨
  (G.turn x ≠ c ∧ (∃ y, G.step x y) ∧ ∀ y, G.step x y → P y)

/-- A local controlled invariant for nonloss, with no progress bound on plays. -/
structure ControlledInvariant (G : Arena X) (c : Bool) (I : X → Prop) : Prop where
  no_opposing_win : ∀ {x}, I x → ¬ G.won (!c) x
  own_move : ∀ {x}, I x → G.turn x = c → (∃ y, G.step x y) →
    ∃ y, G.step x y ∧ I y
  other_move : ∀ {x y}, I x → G.turn x ≠ c → G.step x y → I y

variable {G : Arena X} {c : Bool} {x : X}

/-- A controlled invariant excludes an opposing inductive win. -/
theorem safe_of_controlledInvariant {I : X → Prop} (hI : ControlledInvariant G c I)
    (hx : I x) : Safe G c x := by
  intro h
  induction h with
  | terminal hw => exact hI.no_opposing_win hx hw
  | own ht he _ ih =>
    exact ih (hI.other_move hx (by simp [ht]) he)
  | @other x₀ ht hl _ ih =>
    have hc : G.turn x₀ = c := by simpa using Bool.eq_not_of_ne ht
    obtain ⟨y, he, hy⟩ := hI.own_move hx hc hl
    exact ih y he hy

/-- The full nonloss region is itself a controlled invariant. -/
theorem safe_controlledInvariant (G : Arena X) (c : Bool) :
    ControlledInvariant G c (Safe G c) := by
  classical
  constructor
  · intro x hx hw
    exact hx (.terminal hw)
  · intro x hx ht hl
    apply Classical.byContradiction
    intro h
    apply hx
    refine .other (by simp [ht]) hl ?_
    intro y he
    apply Classical.byContradiction
    intro hy
    exact h ⟨y, he, hy⟩
  · intro x y hx ht he hy
    exact hx (.own (Bool.eq_not_of_ne ht) he hy)

/-- Nonloss is equivalent to membership in some local controlled invariant. -/
theorem safe_iff_controlledInvariant :
    Safe G c x ↔ ∃ I : X → Prop, ControlledInvariant G c I ∧ I x := by
  constructor
  · intro hx
    exact ⟨Safe G c, safe_controlledInvariant G c, hx⟩
  · rintro ⟨I, hI, hx⟩
    exact safe_of_controlledInvariant hI hx

/-- The victory region also satisfies the local nonloss obligations. -/
theorem force_controlledInvariant (G : Arena X) (c : Bool) :
    ControlledInvariant G c (Force G c) := by
  constructor
  · intro x hx hw
    cases hx with
    | terminal hc => exact G.won_disjoint hc hw
    | own _ he _ => exact G.won_terminal hw he
    | other _ hl _ =>
      obtain ⟨y, he⟩ := hl
      exact G.won_terminal hw he
  · intro x hx ht hl
    cases hx with
    | terminal hw =>
      obtain ⟨y, he⟩ := hl
      exact (G.won_terminal hw he).elim
    | own _ he hy => exact ⟨_, he, hy⟩
    | other hne _ _ => exact (hne ht).elim
  · intro x y hx ht he
    cases hx with
    | terminal hw => exact (G.won_terminal hw he).elim
    | own hc _ _ => exact (ht hc).elim
    | other _ _ hAll => exact hAll y he

/-- Victory implies nonloss. -/
theorem Force.safe (h : Force G c x) : Safe G c x :=
  safe_of_controlledInvariant (force_controlledInvariant G c) h

/-- Thresholds are met at the asserted terminal boundaries. -/
theorem TerminalGoal.goal {k : Bool} (h : TerminalGoal G c k x) : Goal G c k x := by
  cases k with
  | true => exact Force.terminal h.2
  | false =>
    intro hf
    cases hf with
    | terminal hwon => exact h.2 hwon
    | own _ he _ => exact h.1 ⟨_, he⟩
    | other _ hl _ => exact h.1 hl

/-- A legal own opening can carry either guarantee back to its predecessor. -/
theorem Goal.of_own_step {k : Bool} {y : X} (ht : G.turn x = c) (he : G.step x y)
    (h : Goal G c k y) : Goal G c k x := by
  cases k with
  | true => exact Force.own ht he h
  | false =>
    intro hf
    cases hf with
    | terminal hwon => exact G.won_terminal hwon he
    | own htc _ _ => simp [ht] at htc
    | other _ _ hAll => exact h (hAll y he)

/-- If a victory claim fails, a locally proposed advance has a child at which
victory still fails. No progress bound on the losing region is needed. -/
private theorem not_force_advance {P : X → Prop} (hx : ¬ Force G c x)
    (h : Advance G c P x) : ∃ y, P y ∧ ¬ Force G c y := by
  classical
  rcases h with ⟨ht, y, he, hP⟩ | ⟨ht, hl, hAll⟩
  · exact ⟨y, hP, fun hy ↦ hx (.own ht he hy)⟩
  · apply Classical.byContradiction
    intro hNone
    apply hx
    refine .other ht hl ?_
    intro y he
    apply Classical.byContradiction
    intro hy
    exact hNone ⟨y, hAll y he, hy⟩

/-- Induct on the opposing win witnessing failure of nonloss. Every proposed
advance must have a child at which the induction hypothesis is available.
This directly supports infinite branching, with no bound on the win tree height. -/
private theorem weak_bad_induction {P : X → Prop}
    (hInd : ∀ x, ¬ Safe G c x →
      (∀ Q : X → Prop, Advance G c Q x → ∃ y, Q y ∧ ¬ Safe G c y ∧ P y) → P x)
    (hx : ¬ Safe G c x) : P x := by
  classical
  have hf : Force G (!c) x := not_not.mp hx
  clear hx
  induction hf with
  | terminal hw =>
    apply hInd _ (fun h ↦ h (.terminal hw))
    intro Q hQ
    rcases hQ with ⟨_, y, he, _⟩ | ⟨_, ⟨y, he⟩, _⟩ <;>
      exact (G.won_terminal hw he).elim
  | own ht he hy ih =>
    apply hInd _ (fun h ↦ h (.own ht he hy))
    intro Q hQ
    rcases hQ with ⟨hc, _, _, _⟩ | ⟨_, _, hAll⟩
    · exfalso
      simp [hc] at ht
    · exact ⟨_, hAll _ he, fun h ↦ h hy, ih⟩
  | other ht hl hAll ih =>
    apply hInd _ (fun h ↦ h (.other ht hl hAll))
    intro Q hQ
    rcases hQ with ⟨_, y, he, hQy⟩ | ⟨hc, _, _⟩
    · exact ⟨y, hQy, fun h ↦ h (hAll y he), ih y he⟩
    · exact (ht (Bool.eq_not_of_ne hc)).elim

/-- The local transfer contract may choose either terminal discharge or a legal
advance of exactly one coordinate. Mode updates can depend on the successor.
Only moves in a strict coordinate must decrease `rank`. -/
def TransferCertificate (A : Arena X) (B : Arena Y) (a b k l : Bool)
    (R : M → X → Y → Prop) (rank : M → X → Y → Nat) : Prop :=
  ∀ m x y, R m x y →
    TerminalGoal A a k x ∨ TerminalGoal B b l y ∨
    Advance A a (fun x' ↦ ∃ m', R m' x' y ∧
      (k = true → rank m' x' y < rank m x y)) x ∨
    Advance B b (fun y' ↦ ∃ m', R m' x y' ∧
      (l = true → rank m' x y' < rank m x y)) y

variable {A : Arena X} {B : Arena Y} {a b : Bool}
variable {R : M → X → Y → Prop} {rank : M → X → Y → Nat}

private theorem both_strict (hCert : TransferCertificate A B a b true true R rank) :
    ∀ n m x y, rank m x y = n → R m x y → ¬ Force A a x → ¬ Force B b y → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m x y hr hR hA hB
    rcases hCert m x y hR with hterm | hterm | hstep | hstep
    · exact hA hterm.goal
    · exact hB hterm.goal
    · obtain ⟨x', ⟨m', hR', hr'⟩, hA'⟩ := not_force_advance hA hstep
      exact ih _ (hr ▸ hr' rfl) m' x' y rfl hR' hA' hB
    · obtain ⟨y', ⟨m', hR', hr'⟩, hB'⟩ := not_force_advance hB hstep
      exact ih _ (hr ▸ hr' rfl) m' x y' rfl hR' hA hB'

private theorem weak_strict (hCert : TransferCertificate A B a b false true R rank)
    {x : X} (hA : ¬ Safe A a x) :
    ∀ m y, R m x y → ¬ Force B b y → False := by
  refine weak_bad_induction (P := fun x ↦ ∀ m y, R m x y → ¬ Force B b y → False) ?_ hA
  intro x hA ihA
  have hRank : ∀ n m y, rank m x y = n → R m x y → ¬ Force B b y → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro m y hr hR hB
      rcases hCert m x y hR with hterm | hterm | hstep | hstep
      · exact hA hterm.goal
      · exact hB hterm.goal
      · obtain ⟨x', ⟨m', hR', _⟩, _, h'⟩ := ihA _ hstep
        exact h' m' y hR' hB
      · obtain ⟨y', ⟨m', hR', hr'⟩, hB'⟩ := not_force_advance hB hstep
        exact ih _ (hr ▸ hr' rfl) m' y' rfl hR' hB'
  intro m y hR hB
  exact hRank _ m y rfl hR hB

private theorem weak_weak (hCert : TransferCertificate A B a b false false R rank)
    {x : X} (hA : ¬ Safe A a x) :
    ∀ y, ¬ Safe B b y → ∀ m, R m x y → False := by
  refine weak_bad_induction
    (P := fun x ↦ ∀ y, ¬ Safe B b y → ∀ m, R m x y → False) ?_ hA
  intro x hA ihA y hB
  refine weak_bad_induction (P := fun y ↦ ∀ m, R m x y → False) ?_ hB
  intro y hB ihB m hR
  rcases hCert m x y hR with hterm | hterm | hstep | hstep
  · exact hA hterm.goal
  · exact hB hterm.goal
  · obtain ⟨x', ⟨m', hR', _⟩, _, h'⟩ := ihA _ hstep
    exact h' y hB m' hR'
  · obtain ⟨y', ⟨m', hR', _⟩, _, h'⟩ := ihB _ hstep
    exact h' m' hR'

/-- Exchanging the coordinates also exchanges their players and thresholds. -/
theorem TransferCertificate.swap {k l : Bool}
    (h : TransferCertificate A B a b k l R rank) :
    TransferCertificate B A b a l k (fun m y x ↦ R m x y) (fun m y x ↦ rank m x y) := by
  intro m y x hR
  rcases h m x y hR with hx | hy | hx | hy
  · exact Or.inr (Or.inl hx)
  · exact Or.inl hy
  · exact Or.inr (Or.inr (Or.inr hx))
  · exact Or.inr (Or.inr (Or.inl hy))

/-- Strategy transfer: from each related pair at least one coordinate meets
its own threshold. In the weak cases, the proof descends through opposing
inductive wins. In the strict cases, it descends through the natural rank.
Weak moves may reset the rank freely, even in a mixed-threshold certificate. -/
theorem goal_or_goal {k l : Bool} (hCert : TransferCertificate A B a b k l R rank)
    {m : M} {x : X} {y : Y} (hR : R m x y) : Goal A a k x ∨ Goal B b l y := by
  classical
  apply Classical.byContradiction
  intro h
  obtain ⟨hA, hB⟩ := not_or.mp h
  cases k <;> cases l
  · exact weak_weak hCert hA y hB m hR
  · exact weak_strict hCert hA m y hR hB
  · exact weak_strict hCert.swap hB m x hR hA
  · exact both_strict hCert _ m x y rfl hR hA hB

/-- For a related root and its legal own opening, equal thresholds and colors
transfer the disjunction to the original root. -/
theorem goal_of_own_opening {k : Bool} {S : M → X → X → Prop}
    {r : M → X → X → Nat} (hCert : TransferCertificate G G c c k k S r)
    {s t : X} {m : M} (ht : G.turn s = c) (he : G.step s t) (hR : S m s t) : Goal G c k s := by
  rcases goal_or_goal hCert hR with hs | hnext
  · exact hs
  · exact Goal.of_own_step ht he hnext

/-- A weak transfer certificate yields nonloss at the root. -/
theorem safe_of_own_opening {S : M → X → X → Prop} {r : M → X → X → Nat}
    (hCert : TransferCertificate G G c c false false S r) {s t : X} {m : M}
    (ht : G.turn s = c) (he : G.step s t) (hR : S m s t) : Safe G c s :=
  goal_of_own_opening hCert ht he hR

/-- A strict transfer certificate yields forced victory at the root. -/
theorem force_of_own_opening {S : M → X → X → Prop} {r : M → X → X → Nat}
    (hCert : TransferCertificate G G c c true true S r) {s t : X} {m : M}
    (ht : G.turn s = c) (he : G.step s t) (hR : S m s t) : Force G c s :=
  goal_of_own_opening hCert ht he hR

end StrategyTransfer
