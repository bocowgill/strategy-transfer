module

public import Mathlib

@[expose] public section

/-!
# Local strategy-transfer certificates for games with draws

A legal arena is a turn-labelled directed state graph with disjoint terminal
winning labels. Unlabelled dead ends and infinite play are draws. A forced
win is the least reachability predicate. Nonloss means the other player
cannot force a win. The certificate can advance one coordinate at a time
and update its internal mode after the opponent responds; progress is
required only on coordinates whose threshold is victory.

A cap is a bound on a natural-valued descent rank over related states.
It measures delays in this certificate calculus. No bound on certificate
description length, computation time, or the cost of finding a certificate
is assumed. The model allows infinite state spaces and infinite branching.
-/

namespace StrategyTransfer
universe u v w i j

/-- Two-player directed arena with winning labels only at sinks. -/
structure Arena (X : Type u) where
  turn : X → Bool
  step : X → X → Prop
  won : Bool → X → Prop
  won_terminal : ∀ {c x y}, won c x → ¬ step x y
  won_disjoint : ∀ {c x}, won c x → ¬ won (!c) x

variable {X : Type u} {Y : Type v} {M : Type w}

/-- Inductive forced victory. An opposing turn must have a legal move. -/
inductive Force (G : Arena X) (c : Bool) : X → Prop where
  | terminal {x} : G.won c x → Force G c x
  | own {x y} : G.turn x = c → G.step x y → Force G c y → Force G c x
  | other {x} : G.turn x ≠ c → (∃ y, G.step x y) →
      (∀ y, G.step x y → Force G c y) → Force G c x

/-- No opposing forced victory. -/
def Safe (G : Arena X) (c : Bool) (x : X) : Prop := ¬ Force G (!c) x

/-- Victory when k is true, nonloss when k is false. -/
def Goal (G : Arena X) (c k : Bool) (x : X) : Prop :=
  if k then Force G c x else Safe G c x

/-- A sink meets the indicated threshold. -/
def TerminalGoal (G : Arena X) (c k : Bool) (x : X) : Prop :=
  (¬ ∃ y, G.step x y) ∧ (if k then G.won c x else ¬ G.won (!c) x)

/-- Existential choice for the beneficiary, universal coverage for the opponent. -/
def Advance (G : Arena X) (c : Bool) (P : X → Prop) (x : X) : Prop :=
  (G.turn x = c ∧ ∃ y, G.step x y ∧ P y) ∨
  (G.turn x ≠ c ∧ (∃ y, G.step x y) ∧ ∀ y, G.step x y → P y)

/-- Local invariant with a preserving friendly move whenever one is required. -/
structure ControlledInvariant (G : Arena X) (c : Bool) (I : X → Prop) : Prop where
  no_opposing_win : ∀ {x}, I x → ¬ G.won (!c) x
  own_move : ∀ {x}, I x → G.turn x = c → (∃ y, G.step x y) →
    ∃ y, G.step x y ∧ I y
  other_move : ∀ {x y}, I x → G.turn x ≠ c → G.step x y → I y

section Safety
variable {G : Arena X} {c : Bool} {x : X}

/-- Nonloss is equivalent to belonging to a controlled invariant. -/
theorem safe_iff_controlledInvariant :
    Safe G c x ↔ ∃ I : X → Prop, ControlledInvariant G c I ∧ I x := by
  sorry

end Safety

/-- One terminal discharge or one locally covered advance. Only a strict move costs rank. -/
def TransferCertificate (A : Arena X) (B : Arena Y) (a b k l : Bool)
    (R : M → X → Y → Prop) (rank : M → X → Y → Nat) : Prop :=
  ∀ m x y, R m x y →
    TerminalGoal A a k x ∨ TerminalGoal B b l y ∨
    Advance A a (fun x' ↦ ∃ m', R m' x' y ∧
      (k = true → rank m' x' y < rank m x y)) x ∨
    Advance B b (fun y' ↦ ∃ m', R m' x y' ∧
      (l = true → rank m' x y' < rank m x y)) y

section Soundness
variable {A : Arena X} {B : Arena Y} {a b : Bool}
variable {R : M → X → Y → Prop} {rank : M → X → Y → Nat}

/-- Soundness for all four pairs of victory and nonloss thresholds. -/
theorem goal_or_goal {k l : Bool} (hCert : TransferCertificate A B a b k l R rank)
    {m : M} {x : X} {y : Y} (hR : R m x y) : Goal A a k x ∨ Goal B b l y := by
  sorry

end Soundness

/-- Winning within d individual moves under every opposing response. -/
def Within (G : Arena X) (c : Bool) : ℕ → X → Prop
  | 0, z => G.won c z
  | d+1, z => G.won c z ∨ Advance G c (Within G c d) z

/-- Capped certificate with the residual rank itself as mode. -/
def Capped (A : Arena X) (B : Arena Y) (a b k l : Bool) (n : ℕ) (x : X) (y : Y) : Prop :=
  ∃ R : ℕ → X → Y → Prop, TransferCertificate A B a b k l R (fun i _ _ ↦ i) ∧
    (∀ i x y, R i x y → i ≤ n) ∧ R n x y

section TimeBounds
variable {A : Arena X} {B : Arena Y} {a b k l : Bool} {x : X} {y : Y}
variable {t n : ℕ} {R : M → X → Y → Prop} {r : M → X → Y → ℕ} {m : M}

/-- A bounded opposing win on the weak board gives the stated strict deadline. -/
theorem TransferCertificate.time (cert : TransferCertificate A B a b true false R r)
    (cap : ∀ m x y, R m x y → r m x y ≤ n) (h : R m x y) (w : Within B (!b) t y) :
    Within A a (r m x y + n*t) x := by
  sorry

/-- A strict/strict certificate yields one of two wins within its current rank. -/
theorem TransferCertificate.strict_time (cert : TransferCertificate A B a b true true R r)
    (h : R m x y) : Within A a (r m x y) x ∨ Within B b (r m x y) y := by
  sorry

/-- Exact mixed-cap characterization, assuming every opposing win at y has a finite deadline. -/
theorem capped_iff (bounds : Force B (!b) y → ∃ d, Within B (!b) d y) :
    Capped A B a b true false n x y ↔
      ∀ t, Within B (!b) t y → Within A a (n * (t+1)) x := by
  sorry

/-- Exact strict-cap characterization by the two actual winning deadlines. -/
theorem strict_capped_iff : Capped A B a b true true n x y ↔
    Within A a n x ∨ Within B b n y := by
  sorry

end TimeBounds

section Composition
variable {Z : Type w} {M' : Type i} {N : Type j}

/-- Remember both original modes and the hidden middle state. -/
def composeRelation (R : M' → X → Y → Prop) (S : N → Y → Z → Prop) :
    (M' × Y × N) → X → Z → Prop :=
  fun p x z ↦ R p.1 x p.2.1 ∧ S p.2.2 p.2.1 z

/-- Combined residual rank; the right component may refill up to n. -/
def composeRank (r : M' → X → Y → Nat) (q : N → Y → Z → Nat) (n : Nat) :
    (M' × Y × N) → X → Z → Nat :=
  fun p x z ↦ r p.1 x p.2.1 * max 1 n + q p.2.2 p.2.1 z

variable {A : Arena X} {B : Arena Y} {C : Arena Z} {a b c k l : Bool}
variable {R : M' → X → Y → Prop} {S : N → Y → Z → Prop}
variable {r : M' → X → Y → Nat} {q : N → Y → Z → Nat} {n : Nat}

/-- Hide a common arena whose two demands are complementary, with the explicit combined rank. -/
theorem TransferCertificate.comp
    (hL : TransferCertificate A B a b k true R r)
    (hH : TransferCertificate B C (!b) c false l S q)
    (hCap : ∀ j y z, S j y z → q j y z ≤ n) :
    TransferCertificate A C a c k l (composeRelation R S) (composeRank r q n) := by
  sorry

end Composition

section CapComposition
variable {Z : Type w}
variable {A : Arena X} {B : Arena Y} {C : Arena Z} {a b c k l : Bool} {x : X} {y : Y} {z : Z}
variable {m n : Nat}

/-- The composed cap is m times max(1,n) plus n. -/
theorem Capped.comp (left : Capped A B a b k true m x y)
    (right : Capped B C (!b) c false l n y z) :
    Capped A C a c k l (m * max 1 n + n) x z := by
  sorry

end CapComposition

section ArbitraryMemory
variable {A : Arena X} {B : Arena Y} {a b k l : Bool} {x : X} {y : Y} {n : ℕ}

/-- Any certificate with a uniform bound normalizes to the capped residual-mode form. -/
theorem TransferCertificate.capped {M : Type*} {R : M → X → Y → Prop}
    {r : M → X → Y → ℕ} {i : M} (cert : TransferCertificate A B a b k l R r)
    (cap : ∀ i x y, R i x y → r i x y ≤ n) (h : R i x y) : Capped A B a b k l n x y := by
  sorry

end ArbitraryMemory

/-- Deterministic alternating countdowns attain the universal bound for every pair of caps. -/
theorem sharp_countdown (m n : ℕ) :
    let d := m * max 1 n + n
    ∃ G : Arena ℕ,
      (∀ i, G.turn i = decide (i % 2 = 1)) ∧
      (∀ i j, G.step i j ↔ i = j+1) ∧
      (∀ c i, G.won c i ↔ c = true ∧ i = 0) ∧
      ∃ b, Capped G G true b true true m d m ∧
        Capped G G (!b) true false true n m d ∧
        ∀ t, Capped G G true true true true t d d ↔ d ≤ t := by
  sorry

section Opening
variable {A : Arena X} {B : Arena Y} {a b k l : Bool} {x s t : X} {y : Y}
variable {R : M → X → Y → Prop} {r : M → X → Y → ℕ} {i : M}

/-- A certificate for the dual input threshold or the output threshold proves the implication. -/
theorem TransferCertificate.transfers
    (cert : TransferCertificate A B (!a) b (!k) l R r)
    (mem : R i x y) (input : Goal A a k x) : Goal B b l y := by
  sorry

/-- Role-exchanging map preserving moves in both local directions and terminal outcomes. -/
structure Exchange (G : Arena X) (H : Arena Y) (J : X → Y) : Prop where
  turn : ∀ x, H.turn (J x) = !G.turn x
  step : ∀ {x z}, G.step x z → H.step (J x) (J z)
  back : ∀ {x y}, H.step (J x) y → ∃ z, G.step x z ∧ J z = y
  terminal : ∀ x c, H.won (!c) (J x) ↔ G.won c x

variable {J : X → Y}

/-- A legal opening and role-swapped comparison imply the opener's chosen threshold. -/
theorem steal_cert (e : Exchange A B J) (ht : A.turn s = a) (move : A.step s t)
    {S : M → Y → X → Prop} {q : M → Y → X → ℕ}
    (cert : TransferCertificate B A (!a) a k k S q)
    (mem : S i (J s) t) : Goal A a k s := by
  sorry

/-- Two legal openings linked by a strict certificate give a bounded first-player win. -/
theorem strict_fork_time {S : M → X → X → Prop} {q : M → X → X → ℕ}
    (ht : A.turn s = a) (left : A.step s x) (right : A.step s t)
    (cert : TransferCertificate A A a a true true S q) (mem : S i x t) :
    Within A a (q i x t+1) s := by
  sorry

end Opening

/-- Local rule for aligned states, with a strictly descending unmatched target repair. -/
structure Repair (A : Arena X) (B : Arena Y) (a b : Bool) (R : X → Y → Prop)
    (height : Y → ℕ) : Prop where
  finish : ∀ {x y}, R x y → (¬∃ z, A.step x z) →
    (¬∃ z, B.step y z) ∧ (A.won a x → B.won b y) ∧ (B.won (!b) y → A.won (!a) x)
  friendly : ∀ {x y z}, R x y → A.turn x = a → A.step x z →
    B.turn y = b ∧ ∃ w, B.step y w ∧ R z w
  hostile : ∀ {x y}, R x y → A.turn x ≠ a → (∃ z, A.step x z) →
    B.turn y ≠ b ∧ (∃ w, B.step y w) ∧ ∀ w, B.step y w →
      (∃ z, A.step x z ∧ R z w) ∨
      (B.turn w = b ∧ ∃ u, B.step w u ∧ R x u ∧ height u < height y)

namespace Repair

/-- Aligned mode or a pending move on one board. -/
inductive Mode (X : Type u) (Y : Type v)
  | aligned
  | inShadow (next : X)
  | inReal (next : Y)

/-- Relational invariant recording the pending move. -/
def expanded (A : Arena X) (B : Arena Y) (a b : Bool) (R : X → Y → Prop) :
    Mode X Y → X → Y → Prop
  | .aligned, x, y => R x y
  | .inShadow z, x, y => A.turn x ≠ a ∧ A.step x z ∧ R z y
  | .inReal w, x, y => B.turn y = b ∧ B.step y w ∧ R x w

/-- Residual used by the implemented two-step repair rule. -/
def rank (height : Y → ℕ) (k : Bool) : Mode X Y → X → Y → ℕ
  | .aligned, _, y => if k then 2*height y+1 else 1
  | .inShadow _, _, _ => if k then 0 else 2
  | .inReal w, _, _ => if k then 2*height w+2 else 0

variable {A : Arena X} {B : Arena Y} {a b : Bool} {R : X → Y → Prop}
variable {height : Y → ℕ} {x : X} {y : Y}

/-- Compile the repair rule into a certificate for either threshold. -/
theorem compile (h : Repair A B a b R height) (k : Bool) :
    TransferCertificate A B (!a) b (!k) k (expanded A B a b R) (rank height k) := by
  sorry

/-- The repair rule preserves the source beneficiary's victory or nonloss. -/
theorem lift (h : Repair A B a b R height) (xy : R x y) {k : Bool}
    (goal : Goal A a k x) : Goal B b k y := by
  sorry

/-- An interruption-height bound yields cap 2*n+2. -/
theorem cap (k : Bool) {n : ℕ} (bound : ∀ y, height y ≤ n)
    (i : Mode X Y) (x : X) (y : Y) : rank height k i x y ≤ 2*n+2 := by
  sorry

end Repair
end StrategyTransfer
