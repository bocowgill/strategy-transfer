module

public import ChessPerfectPlay.StrategyTransfer.Steal

@[expose] public section

/-!
# A rule-level sufficient condition for transfer, with interruptions

An ordinary shadow move is followed by a real move, or conversely.
Alternatively the real opponent can interrupt. A legal real response
restores alignment while a local resource decreases. This resource
may be refilled after an ordinary match. The same rule hypotheses
compile to two different certificates, for safety and for victory.
-/

namespace StrategyTransfer

universe u v
variable {X : Type u} {Y : Type v} {A : Arena X} {B : Arena Y}
variable {a b : Bool} {R : X → Y → Prop} {height : Y → ℕ} {x : X} {y : Y}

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

inductive Mode (X : Type u) (Y : Type v)
  | aligned
  | inShadow (next : X)
  | inReal (next : Y)

def expanded (A : Arena X) (B : Arena Y) (a b : Bool) (R : X → Y → Prop) :
    Mode X Y → X → Y → Prop
  | .aligned, x, y => R x y
  | .inShadow z, x, y => A.turn x ≠ a ∧ A.step x z ∧ R z y
  | .inReal w, x, y => B.turn y = b ∧ B.step y w ∧ R x w

def rank (height : Y → ℕ) (k : Bool) : Mode X Y → X → Y → ℕ
  | .aligned, _, y => if k then 2*height y+1 else 1
  | .inShadow _, _, _ => if k then 0 else 2
  | .inReal w, _, _ => if k then 2*height w+2 else 0

theorem compile (h : Repair A B a b R height) (k : Bool) :
    TransferCertificate A B (!a) b (!k) k (expanded A B a b R) (rank height k) := by
  intro i x y mem
  cases i with
  | inShadow z =>
    obtain ⟨t,m,hz⟩ := mem
    exact .inr (.inr (.inl (.inl ⟨Bool.eq_not_of_ne t,z,m,.aligned,hz,
      by cases k <;> simp [rank]⟩)))
  | inReal w =>
    obtain ⟨t,m,hw⟩ := mem
    exact .inr (.inr (.inr (.inl ⟨t,w,m,.aligned,hw,by cases k <;> simp [rank]⟩)))
  | aligned =>
    change R x y at mem
    by_cases live : ∃ z, A.step x z
    · by_cases turn : A.turn x = a
      · refine .inr (.inr (.inl (.inr ⟨by simp [turn],live,?_⟩)))
        intro z m
        obtain ⟨t,w,edge,linked⟩ := h.friendly mem turn m
        exact ⟨.inReal w,⟨t,edge,linked⟩,by cases k <;> simp [rank]⟩
      obtain ⟨notMe,live',all⟩ := h.hostile mem turn live
      refine .inr (.inr (.inr (.inr ⟨notMe,live',?_⟩)))
      intro w m
      rcases all w m with ⟨z,edge,linked⟩ | ⟨t,u,edge,linked,dec⟩
      · exact ⟨.inShadow z,⟨turn,edge,linked⟩,by cases k <;> simp [rank]⟩
      exact ⟨.inReal u,⟨t,edge,linked⟩,by intro eq; subst k; simp only [rank,ite_true]; omega⟩
    obtain ⟨stop,fwd,back⟩ := h.finish mem live
    cases k
    · by_cases bad : B.won (!b) y
      · exact .inl ⟨live,back bad⟩
      exact .inr (.inl ⟨stop,bad⟩)
    by_cases win : A.won a x
    · exact .inr (.inl ⟨stop,fwd win⟩)
    exact .inl ⟨live,by simpa using win⟩

theorem lift (h : Repair A B a b R height) (xy : R x y) {k : Bool}
    (goal : Goal A a k x) : Goal B b k y :=
  (h.compile k).transfers (show expanded A B a b R .aligned x y from xy) goal

/-- Interruption height is paid twice per round, with one additional
move at a possible final partial match. The ordinary shadow/real
alignment pays just one real move per actual shadow move. -/
theorem cap (k : Bool) {n : ℕ} (bound : ∀ y, height y ≤ n)
    (i : Mode X Y) (x : X) (y : Y) : rank height k i x y ≤ 2*n+2 := by
  cases i with
  | aligned => have := bound y; cases k <;> simp only [rank,ite_false,ite_true,Bool.false_eq_true] <;> omega
  | inShadow => cases k <;> simp only [rank,ite_false,ite_true,Bool.false_eq_true] <;> omega
  | inReal w => have := bound w; cases k <;> simp only [rank,ite_false,ite_true,Bool.false_eq_true] <;> omega

end Repair
end StrategyTransfer
