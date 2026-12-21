module

public import ChessPerfectPlay.StrategyTransfer.Sharp

@[expose] public section

/-!
# From complementary demands to an opening advantage

Turn and color are explicit. Exchanging player labels changes the turn.
The strict threshold is dual to the opposing safety threshold. Draws are
never silently awarded to either player. No assumption of a free pass.
-/

namespace StrategyTransfer

universe u v w

variable {X : Type u} {Y : Type v} {M : Type w}
variable {A : Arena X} {B : Arena Y} {a b k l : Bool} {x s t : X} {y : Y}
variable {R : M → X → Y → Prop} {r : M → X → Y → ℕ} {i : M}

theorem goal_dual : Goal A (!a) (!k) x ↔ ¬ Goal A a k x := by
  cases k <;> simp [Goal, Safe]

theorem TransferCertificate.transfers
    (cert : TransferCertificate A B (!a) b (!k) l R r)
    (mem : R i x y) (input : Goal A a k x) : Goal B b l y :=
  (goal_or_goal cert mem).resolve_left (fun bad ↦ goal_dual.mp bad input)

/-- A color-changing map. It preserves terminal outcomes and legal moves
in both directions locally, with no need to extend it to an involution. -/
structure Exchange (G : Arena X) (H : Arena Y) (J : X → Y) : Prop where
  turn : ∀ x, H.turn (J x) = !G.turn x
  step : ∀ {x z}, G.step x z → H.step (J x) (J z)
  back : ∀ {x y}, H.step (J x) y → ∃ z, G.step x z ∧ J z = y
  terminal : ∀ x c, H.won (!c) (J x) ↔ G.won c x

variable {J : X → Y}

theorem Exchange.force (e : Exchange A B J) (w : Force A a x) : Force B (!a) (J x) := by
  induction w with
  | terminal h => exact .terminal ((e.terminal _ _).mpr h)
  | own ht he _ ih => exact .own (by rw [e.turn,ht]) (e.step he) ih
  | other ht hl _ ih =>
    obtain ⟨_, ed⟩ := hl
    refine .other (by simp [e.turn,ht]) ⟨_, e.step ed⟩ ?_
    intro y step
    obtain ⟨z,move,rfl⟩ := e.back step
    exact ih z move

theorem Exchange.reflect (e : Exchange A B J) (w : Force B (!a) y) :
    ∀ x, J x = y → Force A a x := by
  induction w with
  | terminal h =>
    rintro x rfl
    exact .terminal ((e.terminal _ _).mp h)
  | own ht he _ ih =>
    rintro x rfl
    obtain ⟨z,move,rfl⟩ := e.back he
    exact .own (by simpa [e.turn] using ht) move (ih z rfl)
  | other ht hl _ ih =>
    rintro x rfl
    obtain ⟨_,ed⟩ := hl
    obtain ⟨z,move,_⟩ := e.back ed
    exact .other (by simpa [e.turn] using ht) ⟨z,move⟩
      (fun z move ↦ ih _ (e.step move) z rfl)

theorem Exchange.force_iff (e : Exchange A B J) : Force B (!a) (J x) ↔ Force A a x :=
  ⟨fun w ↦ e.reflect w x rfl, e.force⟩

theorem Exchange.goal (e : Exchange A B J) : Goal B (!a) k (J x) ↔ Goal A a k x := by
  cases k
  · change (¬Force B (!(!a)) (J x)) ↔ ¬Force A (!a) x
    rw [e.force_iff]
  exact e.force_iff

/-- Abstract strategy stealing. Compare the second seat on the original
start (the first seat at the exchanged start) with the first seat after
the opening. The premise forbids only the threshold failure that matters. -/
theorem steal (e : Exchange A B J) (ht : A.turn s = a) (move : A.step s t)
    (rel : Goal B (!(!a)) (!k) (J s) → Goal A a k t) : Goal A a k s := by
  by_contra bad
  have contra : Goal A (!a) (!k) s := goal_dual.mpr bad
  exact bad (.of_own_step ht move (rel (e.goal.mpr contra)))

/-- A weak/weak certificate transfers a putative second-player win to a
first-player nonloss. A strict/strict certificate upgrades second-player
nonloss to first-player victory. In both cases the second-player premise
is supplied by *denying* the conclusion. -/
theorem steal_cert (e : Exchange A B J) (ht : A.turn s = a) (move : A.step s t)
    {S : M → Y → X → Prop} {q : M → Y → X → ℕ}
    (cert : TransferCertificate B A (!a) a k k S q)
    (mem : S i (J s) t) : Goal A a k s := by
  rcases goal_or_goal cert mem with h | h
  · exact e.goal.mp h
  exact .of_own_step ht move h

/-- A genuine win can also come from a fork. Playing to either of two
children is a choice controlled by the opener. Selection need not be easy. -/
theorem fork {S : M → X → X → Prop} {q : M → X → X → ℕ}
    (ht : A.turn s = a) (left : A.step s x) (right : A.step s t)
    (cert : TransferCertificate A A a a k k S q) (mem : S i x t) : Goal A a k s := by
  rcases goal_or_goal cert mem with h | h
  · exact .of_own_step ht left h
  exact .of_own_step ht right h

/-- Suppressing the choice of opening can make the conclusion false.
An unfavorable child need not witness the root goal. -/
theorem strict_fork_time {S : M → X → X → Prop} {q : M → X → X → ℕ}
    (ht : A.turn s = a) (left : A.step s x) (right : A.step s t)
    (cert : TransferCertificate A A a a true true S q) (mem : S i x t) :
    Within A a (q i x t+1) s := by
  rcases cert.strict_time mem with h | h
  · exact .step (.inl ⟨ht, _, left, h⟩)
  exact .step (.inl ⟨ht, _, right, h⟩)

end StrategyTransfer
