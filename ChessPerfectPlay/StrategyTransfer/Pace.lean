module

public import ChessPerfectPlay.StrategyTransfer.Time

@[expose] public section

/-!
# Exact meaning of a uniform cap

The completeness direction uses semantic relations. It calibrates rank
bounds, but does not give a concise algorithm for discovering certificates.
-/

namespace StrategyTransfer
universe u v w

variable {X : Type u} {Y : Type v} {M : Type w}
variable {A : Arena X} {B : Arena Y} {a b : Bool} {x : X} {y : Y}
variable {n i : ℕ}

/-- A universal witness for fixed-cap mixed certificates when hostile wins
on the weak side have bounded time. -/
def Pace (A : Arena X) (B : Arena Y) (a b : Bool) (n i : ℕ) (x : X) (y : Y) : Prop :=
  i ≤ n ∧ (Safe B b y ∨ ∃ d, Delays B b d y ∧ Within A a (i + n*d) x)

/-- A safe position can be used for uncharged play indefinitely. -/
theorem Safe.advance (h : Safe A a x) :
    TerminalGoal A a false x ∨ Advance A a (Safe A a) x := by
  have ctrl := safe_controlledInvariant A a
  by_cases live : ∃ z, A.step x z
  · right
    by_cases ht : A.turn x = a
    · exact .inl ⟨ht, ctrl.own_move h ht live⟩
    exact .inr ⟨ht, live, fun _ ↦ ctrl.other_move h ht⟩
  exact .inl ⟨live, ctrl.no_opposing_win h⟩

theorem terminalGoal_of_won (h : A.won a x) : TerminalGoal A a true x :=
  ⟨fun ⟨_, e⟩ ↦ A.won_terminal h e, h⟩

theorem pace_cert (A : Arena X) (B : Arena Y) (a b : Bool) (n : ℕ) :
    TransferCertificate A B a b true false (Pace A B a b n) (fun i _ _ ↦ i) := by
  rintro i x y ⟨hi, safe | ⟨d, hd, win⟩⟩
  · rcases safe.advance with term | step
    · exact .inr (.inl term)
    exact .inr (.inr (.inr (step.mono fun _ h ↦ ⟨i, ⟨hi, .inl h⟩, by simp⟩)))
  cases i with
  | zero =>
    cases d with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero] at win
      exact .inl (terminalGoal_of_won win)
    | succ d =>
      rcases hd.advance with term | step
      · exact .inr (.inl term)
      rw [Nat.mul_succ, Nat.zero_add, Nat.add_comm] at win
      exact .inr (.inr (.inr (step.mono fun _ h ↦
        ⟨n, ⟨le_rfl, .inr ⟨d, h, win⟩⟩, by simp⟩)))
  | succ i =>
    rw [Nat.succ_add] at win
    rcases win with term | step
    · exact .inl (terminalGoal_of_won term)
    exact .inr (.inr (.inl (step.mono fun _ w ↦
      ⟨i, ⟨Nat.le_of_succ_le hi, .inr ⟨d, hd, w⟩⟩, fun _ ↦ Nat.lt_succ_self _⟩)))

/-- The cap can always be realised using the residual itself as mode. -/
def Capped (A : Arena X) (B : Arena Y) (a b k l : Bool) (n : ℕ) (x : X) (y : Y) : Prop :=
  ∃ R : ℕ → X → Y → Prop, TransferCertificate A B a b k l R (fun i _ _ ↦ i) ∧
    (∀ i x y, R i x y → i ≤ n) ∧ R n x y

theorem capped_iff (bounds : Force B (!b) y → ∃ d, Within B (!b) d y) :
    Capped A B a b true false n x y ↔
      ∀ t, Within B (!b) t y → Within A a (n * (t+1)) x := by
  classical
  constructor
  · rintro ⟨R, cert, cap, h⟩ t ht
    rw [Nat.mul_succ, Nat.add_comm]
    exact cert.time cap h ht
  intro scale
  refine ⟨_, pace_cert A B a b n, fun _ _ _ h ↦ h.1, le_rfl, ?_⟩
  by_cases safe : Safe B b y
  · exact .inl safe
  have ex := bounds (Classical.byContradiction safe)
  refine .inr ⟨Nat.find ex, Delays.of_min (fun _ ht ↦ Nat.find_min' ex ht), ?_⟩
  rw [Nat.add_comm, ← Nat.mul_succ]
  exact scale _ (Nat.find_spec ex)

variable {R : M → X → Y → Prop} {r : M → X → Y → ℕ} {m : M}

/-- A two-sided strict certificate forces one of its games to be winnable
in at most the initial rank. This holds even with unbounded branching. -/
theorem TransferCertificate.strict_time (cert : TransferCertificate A B a b true true R r)
    (h : R m x y) : Within A a (r m x y) x ∨ Within B b (r m x y) y := by
  suffices aux : ∀ i m x y, r m x y ≤ i → R m x y → Within A a i x ∨ Within B b i y
    from aux _ m x y le_rfl h
  intro i
  induction i with
  | zero =>
    intro m x y le mem
    rcases cert m x y mem with term | term | step | step
    · exact .inl term.2
    · exact .inr term.2
    · have bad : Advance A a (fun _ ↦ False) x :=
        step.mono fun _ h' ↦ by obtain ⟨j, _, lt⟩ := h'; have := lt rfl; omega
      rcases bad with ⟨_, _, _, h'⟩ | ⟨_, ⟨z, e⟩, each⟩
      · exact h'.elim
      exact (each z e).elim
    have bad : Advance B b (fun _ ↦ False) y :=
      step.mono fun _ h' ↦ by obtain ⟨j, _, lt⟩ := h'; have := lt rfl; omega
    rcases bad with ⟨_, _, _, h'⟩ | ⟨_, ⟨z, e⟩, each⟩
    · exact h'.elim
    exact (each z e).elim
  | succ i ih =>
    intro m x y le mem
    rcases cert m x y mem with term | term | step | step
    · exact .inl (.terminal term.2)
    · exact .inr (.terminal term.2)
    · by_cases done : Within B b i y
      · exact .inr (done.mono (Nat.le_succ _))
      left
      apply Within.step
      apply step.mono
      rintro z ⟨j, h', lt⟩
      exact (ih j z y (by have := lt rfl; omega) h').resolve_right done
    by_cases done : Within A a i x
    · exact .inl (done.mono (Nat.le_succ _))
    right
    apply Within.step
    apply step.mono
    rintro z ⟨j, h', lt⟩
    exact (ih j x z (by have := lt rfl; omega) h').resolve_left done

theorem strict_capped_iff : Capped A B a b true true n x y ↔
    Within A a n x ∨ Within B b n y := by
  constructor
  · rintro ⟨_, cert, _, h⟩
    exact cert.strict_time h
  intro h
  refine ⟨fun i x y ↦ i ≤ n ∧ (Within A a i x ∨ Within B b i y),
    ?_, fun _ _ _ h ↦ h.1, le_rfl, h⟩
  rintro i x y ⟨le, win | win⟩
  · cases i with
    | zero => exact .inl (terminalGoal_of_won win)
    | succ i =>
      rcases win with term | step
      · exact .inl (terminalGoal_of_won term)
      exact .inr (.inr (.inl (step.mono fun _ w ↦
        ⟨i, ⟨Nat.le_of_succ_le le, .inl w⟩, fun _ ↦ Nat.lt_succ_self _⟩)))
  cases i with
  | zero => exact .inr (.inl (terminalGoal_of_won win))
  | succ i =>
    rcases win with term | step
    · exact .inr (.inl (terminalGoal_of_won term))
    exact .inr (.inr (.inr (step.mono fun _ w ↦
      ⟨i, ⟨Nat.le_of_succ_le le, .inr w⟩, fun _ ↦ Nat.lt_succ_self _⟩)))

end StrategyTransfer
