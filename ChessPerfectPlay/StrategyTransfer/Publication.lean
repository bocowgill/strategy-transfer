module

public import ChessPerfectPlay.StrategyTransfer.Repair

@[expose] public section

namespace StrategyTransfer

/-- For every two input caps, deterministic alternating countdowns attain
the universal composition bound. The witness arena is specified by its
actual moves, turns and terminal labels. -/
theorem sharp_countdown (m n : ℕ) :
    let d := m * max 1 n + n
    ∃ G : Arena ℕ,
      (∀ i, G.turn i = decide (i % 2 = 1)) ∧
      (∀ i j, G.step i j ↔ i = j+1) ∧
      (∀ c i, G.won c i ↔ c = true ∧ i = 0) ∧
      ∃ b, Capped G G true b true true m d m ∧
        Capped G G (!b) true false true n m d ∧
        ∀ t, Capped G G true true true true t d d ↔ d ≤ t := by
  intro d
  exact ⟨Clock.path, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl, Clock.sharp m n⟩

end StrategyTransfer
