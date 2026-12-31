module
import all Lean.Meta.Tactic.BVDecide.Normalize.Enums
import all Lean.Meta.ArgsPacker
import all Std.Data.DHashMap.Internal.Defs
import all Init.Data.Nat.Power2.Basic
import Init.Data.Nat.Power2.Lemmas
import Init.Data.Nat.Power2.Bitwise
import Init.Data.Nat.Bitwise.Lemmas

/- These imports make the library's actual implementation bodies visible.
   No replicas of the three functions are defined here. -/
namespace Widths
open Lean.Meta.Tactic.BVDecide.Normalize

theorem positive (n : Nat) (hn : 0 < n) :
    getBitVecSize n = n.nextPowerOfTwo.log2 := by
  have hlo := Nat.log2_self_le (Nat.ne_of_gt hn)
  have hhi := Nat.lt_log2_self (n := n)
  unfold getBitVecSize
  dsimp only
  split
  next h =>
    have he : 2 ^ n.log2 = n := eq_of_beq h
    rw [Nat.nextPowerOfTwo_eq_self (show n.isPowerOfTwo from ⟨_, he.symm⟩)]
  next h =>
    have hne : 2 ^ n.log2 ≠ n := fun he => h (beq_iff_eq.mpr he)
    have hup := Nat.nextPowerOfTwo_le (Nat.le_of_lt hhi) ⟨_, rfl⟩
    have hlow := Nat.le_nextPowerOfTwo n
    obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo n
    rw [hk] at hup hlow ⊢
    rw [Nat.log2_two_pow]
    have hk1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hup
    have hk2 : n.log2 < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne hlo hne) hlow)
    omega

theorem at_zero : getBitVecSize 0 = 1 ∧ (0 : Nat).nextPowerOfTwo.log2 = 0 := by
  have he : (0 : Nat).nextPowerOfTwo = 1 := by
    have hu := Nat.nextPowerOfTwo_le (Nat.zero_le 1) Nat.isPowerOfTwo_one
    have hl := Nat.pos_of_isPowerOfTwo (Nat.isPowerOfTwo_nextPowerOfTwo 0)
    omega
  rw [he]
  simp [getBitVecSize, Nat.log2_def]

theorem shifted (n : Nat) (hn : 0 < n) :
    getBitVecSize (n+1) = n.log2 + 1 := by
  rw [positive (n+1) (by omega)]
  have hlo := Nat.log2_self_le (Nat.ne_of_gt hn)
  have hu := Nat.nextPowerOfTwo_le (show n+1 ≤ 2^(n.log2+1) from Nat.lt_log2_self) ⟨_, rfl⟩
  have hl := Nat.le_nextPowerOfTwo (n+1)
  obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo (n+1)
  rw [hk] at hu hl ⊢
  rw [Nat.log2_two_pow]
  have hk1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu
  have hk2 := (Nat.log2_lt (Nat.ne_of_gt hn)).mpr (show n < 2^k from hl)
  omega

theorem jump (n : Nat) (hn : 0 < n) :
    getBitVecSize (n+1) - getBitVecSize n = if 2^n.log2 = n then 1 else 0 := by
  rw [shifted n hn]
  simp only [getBitVecSize, beq_iff_eq]
  split <;> omega

theorem power (n : Nat) : 2^n.log2 = n ↔ n.isPowerOfTwo := by
  constructor
  · exact fun h => ⟨_, h.symm⟩
  · rintro ⟨k, rfl⟩
    rw [Nat.log2_two_pow]

theorem jump_bitwise (n : Nat) (hn : 0 < n) :
    getBitVecSize (n+1) - getBitVecSize n =
      if n &&& (n-1) = 0 then 1 else 0 := by
  rw [jump n hn]
  simp only [power, Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt hn)]

theorem half (n : Nat) : Lean.Meta.ArgsPacker.Mutual.numLeft n = n >>> 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  rfl

theorem buckets (n : Nat) :
    Std.DHashMap.Internal.numBucketsForCapacity n = n + n / 3 := by
  unfold Std.DHashMap.Internal.numBucketsForCapacity
  omega

#print axioms positive
#print axioms at_zero
#print axioms shifted
#print axioms jump
#print axioms power
#print axioms jump_bitwise
#print axioms half
#print axioms buckets
end Widths

namespace Widths
open Lean.Meta.Tactic.BVDecide.Normalize

/-- Expose just the increment of the library's private implementation. -/
public def delta (n : Nat) := getBitVecSize (n+1) - getBitVecSize n

public theorem delta_one (n : Nat) (hn : 0 < n) : delta n = 1 ↔ ∃ k : Nat, n = 2^k := by
  rw [delta, jump n hn]
  simp [power, Nat.isPowerOfTwo]
end Widths
