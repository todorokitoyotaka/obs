import Std
import leanast.Characters

namespace Separation

-- A base may be composite. The cofactor only has to avoid divisibility by b.
theorem factor (b : Nat) (hb : 1 < b) (n : Nat) (hn : 0 < n) :
    ∃ a m : Nat, 0 < m ∧ ¬ b ∣ m ∧ n = b^a * m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : b ∣ n
    · have hp := Nat.div_pos (Nat.le_of_dvd hn h) (by omega)
      obtain ⟨a, m, hm, hnd, he⟩ := ih (n/b) (Nat.div_lt_self hn hb) hp
      refine ⟨a+1, m, hm, hnd, ?_⟩
      rw [Nat.pow_succ', Nat.mul_assoc, ← he, Nat.mul_div_cancel' h]
    · exact ⟨0, n, hn, h, by simp⟩

theorem unique {b a c m l : Nat} (hb : 1 < b) (hm : ¬ b ∣ m) (hl : ¬ b ∣ l)
    (he : b^a * m = b^c * l) : a = c ∧ m = l := by
  induction a generalizing c with
  | zero =>
    cases c with
    | zero => simpa using he
    | succ j =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at he
      exact False.elim (hm ⟨_, he⟩)
  | succ i ih =>
    cases c with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at he
      exact False.elim (hl ⟨_, he.symm⟩)
    | succ j =>
      rw [Nat.pow_succ', Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc] at he
      obtain ⟨e, h⟩ := ih (Nat.mul_left_cancel (by omega) he)
      exact ⟨congrArg Nat.succ e, h⟩

-- Apply to M a m = f (b^a * m) with columns indexed by the admissible m.
theorem one_product {I J : Type} (M : I → J → Rat) :
    (∃ u : I → Rat, ∃ v : J → Rat, ∀ i j, M i j = u i * v j) ↔
    ∀ i k j l, M i j * M k l = M i l * M k j := by
  constructor
  · rintro ⟨u, v, h⟩ i k j l
    simp only [h, Rat.mul_assoc]
    rw [← Rat.mul_assoc (v j), Rat.mul_comm (v j) (u k), Rat.mul_assoc,
        Rat.mul_comm (v j) (v l), ← Rat.mul_assoc (v l), Rat.mul_comm (v l) (u k),
        Rat.mul_assoc]
  · intro h
    by_cases zero : ∀ i j, M i j = 0
    · exact ⟨fun _ => 0, fun _ => 0, fun i j => by rw [zero, Rat.mul_zero]⟩
    have pivot : ∃ k l, M k l ≠ 0 := by
      apply Classical.byContradiction
      intro hn
      exact zero (fun k l => Classical.byContradiction fun e => hn ⟨k, l, e⟩)
    obtain ⟨k, l, hp⟩ := pivot
    refine ⟨fun i => M i l, fun j => M k j / M k l, fun i j => ?_⟩
    calc
      M i j = M i j * M k l / M k l := (Rat.mul_div_cancel hp).symm
      _ = M i l * (M k j / M k l) := by
        rw [h i k j l]
        conv => lhs; lhs; rhs; rw [← Rat.div_mul_cancel (a := M k j) hp]
        rw [← Rat.mul_assoc, Rat.mul_div_cancel hp]

open SignSearch

def r8 (n : Nat) : Int := Int.ofNat (n % 8)

private theorem reduce8 (c n : Nat) : r8 (c * (n%16)) = r8 (c*n) := by
  unfold r8
  apply congrArg Int.ofNat
  rw [Nat.mul_mod, show n%16%8 = n%8 by omega, ← Nat.mul_mod]

private theorem reduce1 (n : Nat) : r8 (n%16) = r8 n := by
  simpa using reduce8 1 n

theorem two_differences (n : Nat) :
    r8 (5*n) - r8 n = 4 * signed 204 n ∧
    r8 (6*n) - r8 (2*n) = 4 * signed 170 n := by
  have h : ∀ j : Fin 16, r8 (5*j.val) - r8 j.val = 4 * signed 204 j.val ∧
      r8 (6*j.val) - r8 (2*j.val) = 4 * signed 170 j.val := by decide
  rw [periodic 204 n, periodic 170 n]
  have e := h ⟨n%16, Nat.mod_lt _ (by decide)⟩
  simpa only [reduce8, reduce1] using e

-- Three rows in the 2-adic splitting, with the row of index ≥3 identically zero.
theorem rows (a m : Nat) (hm : m % 2 = 1) :
    r8 (2^a*m) = match a with
      | 0 => 4 - signed 170 m - 2 * signed 204 m
      | 1 => 4 - 2 * signed 170 m
      | 2 => 4
      | _ => 0 := by
  have h : ∀ j : Fin 16, j.val % 2 = 1 →
      r8 j.val = 4 - signed 170 j.val - 2 * signed 204 j.val ∧
      r8 (2*j.val) = 4 - 2 * signed 170 j.val ∧ r8 (4*j.val) = 4 := by decide
  have e := h ⟨m%16, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  rw [periodic 170 m, periodic 204 m]
  simp only [reduce8, reduce1] at e
  match a with
  | 0 => simpa using e.1
  | 1 => simpa using e.2.1
  | 2 => exact e.2.2
  | k+3 =>
    rw [Nat.pow_add, Nat.mul_comm (2^k), Nat.mul_assoc]
    exact congrArg Int.ofNat (Nat.mul_mod_right 8 (2^k*m))

#print axioms factor
#print axioms unique
#print axioms one_product
#print axioms two_differences
#print axioms rows
end Separation
