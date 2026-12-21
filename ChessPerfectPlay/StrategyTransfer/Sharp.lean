module

public import ChessPerfectPlay.StrategyTransfer.Pace

@[expose] public section

/-!
# Sharp hiding bound, already for alternating deterministic games

Each example has a line of length d to victory. Both inputs have the
required caps. Even an unrelated output certificate with arbitrary
internal memory needs the stated initial rank.
-/

namespace StrategyTransfer

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
variable {A : Arena X} {B : Arena Y} {C : Arena Z} {a b c k l : Bool} {x : X} {y : Y} {z : Z}
variable {m n : ℕ}

theorem Capped.swap (h : Capped A B a b k l n x y) : Capped B A b a l k n y x := by
  obtain ⟨_, cert, cap, here⟩ := h
  exact ⟨_, cert.swap, fun i y x ↦ cap i x y, here⟩

/-- Re-index arbitrary bounded certificates, keeping witnesses with smaller
actual residual, so mode n is available everywhere in their support. -/
theorem TransferCertificate.capped {M : Type*} {R : M → X → Y → Prop}
    {r : M → X → Y → ℕ} {i : M} (cert : TransferCertificate A B a b k l R r)
    (cap : ∀ i x y, R i x y → r i x y ≤ n) (h : R i x y) : Capped A B a b k l n x y := by
  refine ⟨fun j x y ↦ j ≤ n ∧ ∃ i, R i x y ∧ r i x y ≤ j,
    ?_, fun _ _ _ h ↦ h.1, le_rfl, i, h, cap i x y h⟩
  rintro j x y ⟨_, i, mem, le⟩
  rcases cert i x y mem with w | w | step | step
  · exact .inl w
  · exact .inr (.inl w)
  · exact .inr (.inr (.inl (step.mono fun x' ⟨i', h', lt⟩ ↦
      ⟨_, ⟨cap i' x' y h', i', h', le_rfl⟩, fun k ↦ Nat.lt_of_lt_of_le (lt k) le⟩)))
  exact .inr (.inr (.inr (step.mono fun y' ⟨i', h', lt⟩ ↦
    ⟨_, ⟨cap i' x y' h', i', h', le_rfl⟩, fun k ↦ Nat.lt_of_lt_of_le (lt k) le⟩)))

theorem Capped.comp (left : Capped A B a b k true m x y)
    (right : Capped B C (!b) c false l n y z) :
    Capped A C a c k l (m * max 1 n + n) x z := by
  obtain ⟨R, hR, capR, atR⟩ := left
  obtain ⟨S, hS, capS, atS⟩ := right
  refine (hR.comp hS capS).capped (i := (m, y, n)) ?_ ⟨atR, atS⟩
  rintro ⟨i, t, j⟩ x z ⟨hr, hs⟩
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (capR i x t hr)) (capS j t z hs)

namespace Clock

def path : Arena ℕ where
  turn i := decide (i % 2 = 1)
  step i j := i = j+1
  won c i := c = true ∧ i = 0
  won_terminal := by rintro _ _ _ ⟨_, rfl⟩ h; omega
  won_disjoint := by rintro _ _ ⟨rfl, _⟩ ⟨h, _⟩; cases h

theorem duration (i d : ℕ) : Within path true d i ↔ i ≤ d := by
  induction d generalizing i with
  | zero => simp [Within, path]
  | succ d ih =>
    constructor
    · rintro (w | ⟨_, j, e, h⟩ | ⟨_, ⟨j, e⟩, all⟩)
      · obtain ⟨_, rfl⟩ := w
        exact Nat.zero_le _
      · exact e ▸ Nat.succ_le_succ ((ih j).mp h)
      have le := (ih j).mp (all j e)
      change i = j+1 at e
      omega
    intro le
    cases i with
    | zero => exact .terminal ⟨rfl, rfl⟩
    | succ i =>
      have w := (ih i).mpr (Nat.le_of_succ_le_succ le)
      apply Within.step
      by_cases ht : path.turn (i+1) = true
      · exact .inl ⟨ht, i, rfl, w⟩
      refine .inr ⟨ht, ⟨i, rfl⟩, fun j e ↦ ?_⟩
      exact (Nat.succ.inj e : i = j) ▸ w

theorem inputs (m n : ℕ) :
    let d := m * max 1 n + n
    ∃ b, Capped path path true b true true m d m ∧
      Capped path path (!b) true false true n m d := by
  intro d
  cases n with
  | zero =>
    refine ⟨false, strict_capped_iff.mpr (.inl ((duration _ _).mpr (by simp [d]))), ?_⟩
    have safe := ((duration m m).mpr le_rfl).force.safe
    exact ⟨_, (pace_cert path path true true 0).swap, fun _ _ _ h ↦ h.1, le_rfl, .inl safe⟩
  | succ n =>
    refine ⟨true, strict_capped_iff.mpr (.inr ((duration _ _).mpr le_rfl)), Capped.swap ?_⟩
    apply (capped_iff (fun _ ↦ ⟨m, (duration m m).mpr le_rfl⟩)).mpr
    intro t ht
    apply (duration _ _).mpr
    have le := (duration m t).mp ht
    dsimp [d]
    rw [max_eq_right (by omega : 1 ≤ n+1), Nat.mul_comm (n+1), Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _

theorem necessary {M : Type*} {R : M → ℕ → ℕ → Prop}
    {r : M → ℕ → ℕ → ℕ} {i : M} {d : ℕ}
    (cert : TransferCertificate path path true true true true R r) (h : R i d d) :
    d ≤ r i d d := by
  exact (duration _ _).mp ((cert.strict_time h).elim id id)

/-- For every two caps, there are composable inputs and no strictly cheaper
output. The exposed states are identical countdowns, including at n = 0. -/
theorem sharp (m n : ℕ) :
    let d := m * max 1 n + n
    ∃ b, Capped path path true b true true m d m ∧
      Capped path path (!b) true false true n m d ∧
      ∀ t, Capped path path true true true true t d d ↔ d ≤ t := by
  intro d
  obtain ⟨b, l, r⟩ := inputs m n
  exact ⟨b, l, r, fun t ↦ by rw [strict_capped_iff, or_self, duration]⟩

end Clock
end StrategyTransfer
