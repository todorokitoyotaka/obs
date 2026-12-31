import unit.Unit
import leanast.Widths

namespace Widths

/-- A nonzero contribution to the coefficient at n in L_delta * L_odd. -/
def contributes (n : Nat) (p : Nat × Nat) : Prop :=
  p.1 * p.2 = n ∧ delta p.1 = 1 ∧ p.2 % 2 = 1

theorem convolution (n : Nat) (hn : 0 < n) :
    ∃ p, contributes n p ∧ ∀ q, contributes n q → q = p := by
  obtain ⟨f, x, hfx, _, _⟩ := Unit2.op_surj n hn
  refine ⟨(2^f, 2*x+1), ⟨hfx, ?_, by dsimp; omega⟩, ?_⟩
  · exact (delta_one _ (Nat.pow_pos (by decide))).mpr ⟨f, rfl⟩
  · rintro ⟨a, b⟩ ⟨hab, ha, hb⟩
    change a * b = n at hab
    have hpos : 0 < a := Nat.pos_of_mul_pos_right (hab.symm ▸ hn : 0 < a * b)
    obtain ⟨k, hk⟩ := (delta_one a hpos).mp ha
    change b % 2 = 1 at hb
    have hb' : 2 * (b/2) + 1 = b := by omega
    have he : Unit2.op k (b/2) = Unit2.op f x := by
      rw [hfx, Unit2.op, ← hk, hb', hab]
    obtain ⟨hf, hx⟩ := Unit2.op_inj he
    rw [← hf, ← hx, ← hk, hb']

#print axioms convolution
end Widths
