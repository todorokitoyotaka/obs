import Std

namespace OptimalBase

/-- A normalized minor using row 0 and column 1. When f 1 ≠ 0,
    vanishing of all these minors is equivalent to separation. -/
def one (f : Nat → Nat) (b : Nat) : Prop :=
  ∀ a m : Nat, ¬ b ∣ m → f (b^a * m) * f 1 = f (b^a) * f m

private theorem lastColumn {q b : Nat} (hq : 2 ≤ q) (hb : 2 ≤ b) :
    ∃ m, ¬ b ∣ m ∧ m%q = q-1 := by
  have e := Nat.mod_eq_of_lt (show q-1 < q by omega)
  by_cases h : b ∣ q-1
  · refine ⟨q-1+q, ?_, by rw [Nat.add_mod_right, e]⟩
    intro hd
    have hq' := (Nat.dvd_add_iff_right h).mpr hd
    have h1 := Nat.dvd_sub hq' h
    rw [show q-(q-1) = 1 by omega, Nat.dvd_one] at h1
    omega
  · exact ⟨q-1, h, e⟩

theorem remainder (q b : Nat) (hq : 2 ≤ q) (hb : 2 ≤ b) :
    one (fun n => n%q) b ↔ b%q = 0 ∨ b%q = 1 := by
  constructor
  · intro h
    obtain ⟨m, hm, he⟩ := lastColumn hq hb
    have eq := h 1 m hm
    dsimp only at eq
    rw [Nat.pow_one, Nat.mod_eq_of_lt (show 1 < q by omega), Nat.mul_one, he] at eq
    have lt := Nat.mod_lt (b*m) (by omega : q > 0)
    by_cases hbig : 2 ≤ b%q
    · have := Nat.mul_le_mul_right (q-1) hbig
      omega
    omega
  · intro h a m _
    dsimp only
    rw [Nat.mod_eq_of_lt (show 1 < q by omega), Nat.mul_one, Nat.mul_mod, Nat.pow_mod]
    have h1 := Nat.mod_eq_of_lt (show 1 < q by omega)
    rcases h with h | h
    · cases a <;> simp [h, h1]
    · simp [h, h1]

theorem commonLowerBound (b : Nat) (hb : 2 ≤ b)
    (h1 : one (fun n => n%256) b) (h2 : one (fun n => n%100) b) : 6400 ≤ b := by
  have h := (remainder 256 b (by decide) hb).mp h1
  have g := (remainder 100 b (by decide) hb).mp h2
  omega

def gated (n : Nat) := n%2 * (n+1)
def shifted (n : Nat) := (n+2)%4

theorem incompatible (b : Nat) (hb : 2 ≤ b) :
    ¬ (one gated b ∧ one shifted b) := by
  rintro ⟨g, s⟩
  by_cases h : b%2 = 0
  · have h3 : ¬ b ∣ 3 := by
      rintro ⟨k, hk⟩
      have eq := Nat.mul_mod b k 2
      rw [← hk, h] at eq
      simp at eq
    have he := s 2 3 h3
    have he4 : b^2 % 4 = 0 := by
      rw [Nat.pow_mod]
      rcases (show b%4 = 0 ∨ b%4 = 2 by omega) with h4|h4 <;> rw [h4] <;> decide
    unfold shifted at he
    rw [Nat.add_mod (b^2*3), Nat.mul_mod (b^2), he4, Nat.add_mod (b^2), he4] at he
    contradiction
  · have ho : b%2 = 1 := by omega
    have hm : ¬ b ∣ b+2 := by
      intro hd
      have e := (Nat.dvd_add_iff_right (Nat.dvd_refl b)).mpr hd
      have := Nat.le_of_dvd (by decide : 0 < 2) e
      omega
    have he := g 1 (b+2) hm
    unfold gated at he
    rw [Nat.pow_one, Nat.mul_mod b (b+2), ho, show (b+2)%2 = 1 by omega] at he
    simp only [Nat.one_mul, show 1%2 = 1 by decide] at he
    rw [Nat.mul_add b b 2, Nat.add_mul b 1, Nat.one_mul, Nat.mul_add b (b+2), Nat.mul_add b b 2, Nat.mul_one] at he
    have := Nat.mul_le_mul_right b hb
    omega

#print axioms remainder
#print axioms commonLowerBound
#print axioms incompatible
end OptimalBase
