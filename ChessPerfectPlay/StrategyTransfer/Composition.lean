module

public import ChessPerfectPlay.StrategyTransfer.Kernel

@[expose] public section

/-!
# Hiding a shared arena in transfer certificates

When the two demands on the middle arena are victory for one player and
nonloss for the other, simultaneous middle advances admit a common child.
Hiding such advances may use the strict middle rank as a recursion measure.
The composite rank need only be nonincreasing during hidden advances.
-/

namespace StrategyTransfer

universe u v w i j

variable {X : Type u} {Y : Type v} {Z : Type w} {M : Type i} {N : Type j}

variable {G : Arena X} {d : Bool} {x : X} {P Q : X → Prop}

/-- A locally covered advance remains covered if its successor predicate is weakened. -/
theorem Advance.mono (h : Advance G d P x) (hPQ : ∀ y, P y → Q y) : Advance G d Q x := by
  rcases h with ⟨ht, y, he, hy⟩ | ⟨ht, hl, hAll⟩
  · exact Or.inl ⟨ht, y, he, hPQ y hy⟩
  · exact Or.inr ⟨ht, hl, fun y he ↦ hPQ y (hAll y he)⟩

/-- An advance requires a live position. -/
theorem Advance.live (h : Advance G d P x) : ∃ y, G.step x y := by
  rcases h with ⟨_, y, he, _⟩ | ⟨_, hl, _⟩
  · exact ⟨y, he⟩
  · exact hl

/-- Advances for opposite players cover a common legal successor, by using
the existential choice of the player who moves and the other's universal coverage. -/
theorem Advance.common_child (hP : Advance G d P x) (hQ : Advance G (!d) Q x) :
    ∃ y, G.step x y ∧ P y ∧ Q y := by
  rcases hP with ⟨ht, y, he, hy⟩ | ⟨ht, _, hAll⟩
  · rcases hQ with ⟨hu, _, _, _⟩ | ⟨_, _, hQAll⟩
    · simp [ht] at hu
    · exact ⟨y, he, hy, hQAll y he⟩
  · rcases hQ with ⟨_, y, he, hy⟩ | ⟨hu, _, _⟩
    · exact ⟨y, he, hAll y he, hy⟩
    · exact (hu (Bool.eq_not_of_ne ht)).elim

/-- Composite modes remember the hidden position and both component modes. -/
def composeRelation (R : M → X → Y → Prop) (S : N → Y → Z → Prop) :
    (M × Y × N) → X → Z → Prop :=
  fun p x z ↦ R p.1 x p.2.1 ∧ S p.2.2 p.2.1 z

/-- With a right rank cap `n`, this rank is nonincreasing on hidden advances
and strictly decreases on each strict visible advance. -/
def composeRank (r : M → X → Y → Nat) (q : N → Y → Z → Nat) (n : Nat) :
    (M × Y × N) → X → Z → Nat :=
  fun p x z ↦ r p.1 x p.2.1 * max 1 n + q p.2.2 p.2.1 z

variable {A : Arena X} {B : Arena Y} {C : Arena Z} {a b c k l : Bool}
variable {R : M → X → Y → Prop} {S : N → Y → Z → Prop}
variable {r : M → X → Y → Nat} {q : N → Y → Z → Nat} {n : Nat}

/-- Pointwise rank bound on all related composite modes under component bounds `m`, `n`. -/
theorem composeRank_le {m : Nat}
    (hr : ∀ i x y, R i x y → r i x y ≤ m) (hq : ∀ j y z, S j y z → q j y z ≤ n)
    {p : M × Y × N} {x : X} {z : Z} (h : composeRelation R S p x z) :
    composeRank r q n p x z ≤ m * max 1 n + n :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (hr _ _ _ h.1)) (hq _ _ _ h.2)

private theorem hidden_rank_le {r' r₀ q' q₀ n : Nat}
    (hr : r' < r₀) (hq : q' ≤ n) :
    r' * max 1 n + q' ≤ r₀ * max 1 n + q₀ := by
  calc
    r' * max 1 n + q' ≤ r' * max 1 n + max 1 n :=
      Nat.add_le_add_left (Nat.le_trans hq (Nat.le_max_right 1 n)) _
    _ = (r' + 1) * max 1 n := (Nat.succ_mul _ _).symm
    _ ≤ r₀ * max 1 n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr)
    _ ≤ r₀ * max 1 n + q₀ := Nat.le_add_right _ _

private theorem left_advance {i : M} {j : N} {x : X} {y : Y} {z : Z}
    (hS : S j y z)
    (hAdv : Advance A a (fun x' ↦ ∃ i', R i' x' y ∧ (k = true → r i' x' y < r i x y)) x) :
    Advance A a (fun x' ↦ ∃ p', composeRelation R S p' x' z ∧
      (k = true → composeRank r q n p' x' z < composeRank r q n (i, y, j) x z)) x := by
  apply hAdv.mono
  rintro x' ⟨i', hR', hlt⟩
  refine ⟨(i', y, j), ⟨hR', hS⟩, ?_⟩
  intro hk
  have hPos : 0 < max 1 n := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 1 n)
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (hlt hk) hPos) _

private theorem right_advance {i : M} {j : N} {x : X} {y : Y} {z : Z}
    (hR : R i x y)
    (hAdv : Advance C c (fun z' ↦ ∃ j', S j' y z' ∧ (l = true → q j' y z' < q j y z)) z) :
    Advance C c (fun z' ↦ ∃ p', composeRelation R S p' x z' ∧
      (l = true → composeRank r q n p' x z' < composeRank r q n (i, y, j) x z)) z := by
  apply hAdv.mono
  rintro z' ⟨j', hS', hlt⟩
  exact ⟨(i, y, j'), ⟨hR, hS'⟩, fun hl ↦ Nat.add_lt_add_left (hlt hl) _⟩

/-- Hide the middle arena when its two thresholds are complementary demands.
The strict rank of the left certificate bounds the number of hidden advances.
The cap on the right rank permits it to reset without increasing the composite rank.
The opposite orientation follows by swapping the two input certificates and the output. -/
theorem TransferCertificate.comp
    (hL : TransferCertificate A B a b k true R r)
    (hH : TransferCertificate B C (!b) c false l S q)
    (hCap : ∀ j y z, S j y z → q j y z ≤ n) :
    TransferCertificate A C a c k l (composeRelation R S) (composeRank r q n) := by
  intro p x z hp
  induction hd : r p.1 x p.2.1 using Nat.strongRecOn generalizing p with
  | ind d ih =>
    rcases p with ⟨i, y, j⟩
    obtain ⟨hR, hS⟩ := hp
    rcases hL i x y hR with hA | hB | hAdvA | hAdvB
    · exact Or.inl hA
    · rcases hH j y z hS with hB' | hC | hAdvB' | hAdvC
      · have hWin : B.won b y := hB.2
        have hNoWin : ¬ B.won b y := by simpa using hB'.2
        exact (hNoWin hWin).elim
      · exact Or.inr (Or.inl hC)
      · exact (hB.1 hAdvB'.live).elim
      · exact Or.inr (Or.inr (Or.inr (right_advance hR hAdvC)))
    · exact Or.inr (Or.inr (Or.inl (left_advance hS hAdvA)))
    · rcases hH j y z hS with hB' | hC | hAdvB' | hAdvC
      · exact (hB'.1 hAdvB.live).elim
      · exact Or.inr (Or.inl hC)
      · obtain ⟨y', _, ⟨i', hR', hr'⟩, ⟨j', hS', _⟩⟩ := hAdvB.common_child hAdvB'
        have hDecrease : r i' x y' < d := hd ▸ hr' rfl
        have hRank : composeRank r q n (i', y', j') x z ≤
            composeRank r q n (i, y, j) x z :=
          hidden_rank_le (hr' rfl) (hCap j' y' z hS')
        rcases ih _ hDecrease (i', y', j') ⟨hR', hS'⟩ rfl with hA | hC | hA' | hC'
        · exact Or.inl hA
        · exact Or.inr (Or.inl hC)
        · refine Or.inr (Or.inr (Or.inl (hA'.mono ?_)))
          rintro x' ⟨p', hp', hDec⟩
          exact ⟨p', hp', fun hk ↦ Nat.lt_of_lt_of_le (hDec hk) hRank⟩
        · refine Or.inr (Or.inr (Or.inr (hC'.mono ?_)))
          rintro z' ⟨p', hp', hDec⟩
          exact ⟨p', hp', fun hl ↦ Nat.lt_of_lt_of_le (hDec hl) hRank⟩
      · exact Or.inr (Or.inr (Or.inr (right_advance hR hAdvC)))

end StrategyTransfer
