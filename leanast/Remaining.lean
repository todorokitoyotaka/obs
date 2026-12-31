import Std

/-! Base selection for the expressions outside the first library analysis.
    `sep f b` says that f (b^i * m), with b not dividing m, is one product U i * V m. -/
namespace Remaining

def sep (f : Nat → Nat) (b : Nat) : Prop :=
  ∀ i j m l : Nat, ¬ b ∣ m → ¬ b ∣ l → f (b^i*m) * f (b^j*l) = f (b^i*l) * f (b^j*m)

def digit (a q n : Nat) := n / a % q
def clear (n : Nat) := n &&& (n-1)

private theorem not_dvd_one {b : Nat} (hb : 2 ≤ b) : ¬ b ∣ 1 := by
  rw [Nat.dvd_one]; omega

private theorem next {b m : Nat} (hb : 2 ≤ b) (h : b ∣ m) : ¬ b ∣ m+1 := by
  intro g
  exact not_dvd_one hb ((Nat.dvd_add_iff_right h).mpr g)

/-- If f vanishes at m but not at some other admissible column, the whole column m vanishes. -/
private theorem column {f : Nat → Nat} {b m l : Nat} (h : sep f b) (hm : ¬ b ∣ m)
    (hl : ¬ b ∣ l) (z : f m = 0) (nz : f l ≠ 0) (i : Nat) : f (b^i*m) = 0 := by
  have e := h i 0 m l hm hl
  simp only [Nat.pow_zero, Nat.one_mul, z, Nat.mul_zero] at e
  exact (Nat.mul_eq_zero.mp e).resolve_right nz

private theorem digit_pos {a q n : Nat} (h1 : a ≤ n) (h2 : n < a*q) (ha : 0 < a) :
    digit a q n ≠ 0 := by
  have h := Nat.div_lt_of_lt_mul h2
  have := Nat.div_pos h1 ha
  unfold digit
  rw [Nat.mod_eq_of_lt h]
  omega

private theorem digit_zero {a q n : Nat} (h : n < a) : digit a q n = 0 := by
  simp [digit, Nat.div_eq_of_lt h]

/-- Every multiple of a*q separates the digit (n/a)%q. -/
theorem digit_sep (a q c : Nat) (ha : 0 < a) : sep (digit a q) (a*q*c) := by
  have z : ∀ i m, digit a q ((a*q*c)^(i+1)*m) = 0 := by
    intro i m
    have : (a*q*c)^(i+1)*m = a*(q*(c*((a*q*c)^i*m))) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [digit, this, Nat.mul_div_cancel_left _ ha, Nat.mul_mod_right]
  intro i j m l _ _
  cases i <;> cases j <;> simp only [z, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.zero_mul]
  exact Nat.mul_comm _ _

private theorem pow_two_between {a : Nat} (ha : 2 ≤ a) : ∃ k, a ≤ 2^k ∧ 2^k < 2*a := by
  refine ⟨(a-1).log2+1, ?_, ?_⟩
  · have := @Nat.lt_log2_self (a-1)
    omega
  · have := Nat.log2_self_le (show a-1 ≠ 0 by omega)
    rw [Nat.pow_succ]; omega

/-- No base below a*q separates the digit (n/a)%q. With digit_sep, the smallest base is a*q. -/
theorem digit_min (a q b : Nat) (ha : 0 < a) (hq : 2 ≤ q) (hb : 2 ≤ b)
    (h : sep (digit a q) b) : a*q ≤ b := by
  have haq : 2*a ≤ a*q := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left a hq
  apply Nat.le_of_not_lt
  intro hlt
  by_cases ha1 : a = 1
  · subst a
    -- Columns 1 and the last nonzero residue give a nonzero minor.
    simp only [Nat.one_mul] at hlt
    have hm : ∃ m, ¬ b ∣ m ∧ m%q = q-1 := by
      have e := Nat.mod_eq_of_lt (show q-1 < q by omega)
      by_cases hd : b ∣ q-1
      · refine ⟨q-1+q, ?_, by rw [Nat.add_mod_right, e]⟩
        intro g
        have h' := (Nat.dvd_add_iff_right hd).mpr g
        have h1 := Nat.dvd_sub h' hd
        rw [show q-(q-1) = 1 by omega] at h1
        exact not_dvd_one hb h1
      · exact ⟨q-1, hd, e⟩
    obtain ⟨m, hm, he⟩ := hm
    have e := h 1 0 m 1 hm (not_dvd_one hb)
    simp only [digit, Nat.div_one, Nat.pow_one, Nat.pow_zero, Nat.one_mul, Nat.mul_one] at e
    rw [Nat.mod_eq_of_lt (show 1 < q by omega), Nat.mod_eq_of_lt hlt, he] at e
    have := Nat.mod_lt (b*m) (show q > 0 by omega)
    have := Nat.mul_le_mul_right (q-1) hb
    omega
  · have hl : ∃ l, ¬ b ∣ l ∧ digit a q l ≠ 0 := by
      by_cases hd : b ∣ a
      · exact ⟨a+1, next hb hd, digit_pos (by omega) (by omega) ha⟩
      · exact ⟨a, hd, digit_pos (by omega) (by omega) ha⟩
    obtain ⟨l, hl, nz⟩ := hl
    have c1 := column h (not_dvd_one hb) hl (digit_zero (by omega)) nz
    have hba : b < a := by
      apply Nat.lt_of_not_le
      intro hab
      have := c1 1
      rw [Nat.pow_one, Nat.mul_one] at this
      exact digit_pos hab hlt ha this
    by_cases hb2 : b = 2
    · subst b
      obtain ⟨k, h1, h2⟩ := pow_two_between (show 2 ≤ a by omega)
      have := c1 k
      rw [Nat.mul_one] at this
      exact digit_pos h1 (by omega) ha this
    · -- m is the first multiple of b above a, divided by b.
      have hm : ∃ m, ¬ b ∣ m ∧ m < a ∧ a ≤ b*m ∧ b*m < 2*a := by
        have dm := Nat.div_add_mod (a-1) b
        have lt := Nat.mod_lt (a-1) (show b > 0 by omega)
        generalize ht : (a-1)/b = t at dm
        have e1 : b*(t+1) = b*t+b := Nat.mul_succ b t
        have e2 : b*(t+1+1) = b*t+b+b := by rw [Nat.mul_succ, e1]
        have t3 : 3*t ≤ b*t := Nat.mul_le_mul_right t (by omega)
        by_cases hd : b ∣ t+1
        · have hle := Nat.le_of_dvd (by omega) hd
          have b3 : b*2 ≤ b*t := Nat.mul_le_mul_left b (by omega)
          exact ⟨t+1+1, next hb hd, by omega, by omega, by omega⟩
        · exact ⟨t+1, hd, by omega, by omega, by omega⟩
      obtain ⟨m, hm, h1, h2, h3⟩ := hm
      have := column h hm hl (digit_zero h1) nz 1
      rw [Nat.pow_one] at this
      exact digit_pos h2 (by omega) ha this

/-- A nontrivial quotient needs at least two products for every base. -/
theorem quotient_not_sep (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ sep (fun n => n/a) b := by
  intro h
  have pos : ∀ n, a ≤ n → n/a ≠ 0 := fun n hn => by have := Nat.div_pos hn (by omega); omega
  have hl : ∃ l, ¬ b ∣ l ∧ l/a ≠ 0 := by
    by_cases hd : b ∣ a
    · exact ⟨a+1, next hb hd, pos _ (by omega)⟩
    · exact ⟨a, hd, pos _ (by omega)⟩
  obtain ⟨l, hl, nz⟩ := hl
  have := column (f := fun n => n/a) h (not_dvd_one hb) hl (Nat.div_eq_of_lt (by omega)) nz a
  refine pos _ ?_ this
  have := @Nat.lt_pow_self a b (by omega)
  omega

theorem clear_double (n : Nat) : clear (2*n) = 2 * clear n := by
  unfold clear
  cases n with
  | zero => rfl
  | succ k =>
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_zero, Nat.and_mod_two_pow (n := 1)]
    | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.and_div_two,
        show 2*(k+1)/2 = k+1 by omega, show (2*(k+1)-1)/2 = k by omega,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.add_sub_cancel]

theorem clear_odd (n : Nat) : clear (2*n+1) = 2*n := by
  unfold clear
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.and_div_two,
      show (2*n+1)/2 = n by omega, show (2*n+1-1)/2 = n by omega, show 2*n/2 = n by omega,
      Nat.and_self]

theorem clear_zero (n : Nat) (hn : 0 < n) (h : clear n = 0) : ∃ k, n = 2^k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · have hn2 : n = 2*(n/2) := by omega
      rw [hn2, clear_double] at h
      obtain ⟨k, hk⟩ := ih (n/2) (by omega) (by omega) (by omega)
      exact ⟨k+1, by rw [Nat.pow_succ]; omega⟩
    · have hn2 : n = 2*(n/2)+1 := by omega
      rw [hn2, clear_odd] at h
      exact ⟨0, by simp; omega⟩

theorem clear_pow (k n : Nat) : clear (2^k*n) = 2^k * clear n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2^(k+1)*n = 2*(2^k*n) by rw [Nat.pow_succ]; ac_rfl, clear_double, ih, Nat.pow_succ]
    ac_rfl

/-- n &&& (n-1) is one product exactly for the bases that are powers of two. -/
theorem clear_sep (b : Nat) (hb : 2 ≤ b) : sep clear b ↔ ∃ k, b = 2^k := by
  constructor
  · intro h
    have hl : ∃ l, ¬ b ∣ l ∧ clear l ≠ 0 := by
      by_cases hd : b ∣ 3
      · refine ⟨5, ?_, by decide⟩
        have := Nat.le_of_dvd (by decide) hd
        rcases (show b = 2 ∨ b = 3 by omega) with e | e <;> subst b <;> decide
      · exact ⟨3, hd, by decide⟩
    obtain ⟨l, hl, nz⟩ := hl
    have := column h (not_dvd_one hb) hl (by decide) nz 1
    rw [Nat.pow_one, Nat.mul_one] at this
    exact clear_zero b (by omega) this
  · rintro ⟨k, rfl⟩ i j m l _ _
    rw [← Nat.pow_mul, ← Nat.pow_mul, clear_pow, clear_pow, clear_pow, clear_pow]
    ac_rfl

/-- Hence no base is optimal for both n &&& (n-1) and n % 100. -/
theorem no_common_base (b : Nat) (hb : 2 ≤ b) : ¬ (sep clear b ∧ sep (digit 1 100) b) := by
  rintro ⟨h1, h2⟩
  obtain ⟨k, rfl⟩ := (clear_sep b hb).mp h1
  have p5 : ∀ k, 2^k % 5 ≠ 0 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have e2 : 2^k % 2 = 0 := by
    cases k with
    | zero => simp at hb
    | succ k => rw [Nat.pow_succ]; omega
  have e5 := p5 k
  -- 99 is odd, hence an admissible column.
  have hm : ¬ 2^k ∣ 99 := by
    intro hd
    have := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e2) hd
    omega
  have e := h2 1 0 99 1 hm (not_dvd_one hb)
  simp only [digit, Nat.div_one, Nat.pow_one, Nat.pow_zero, Nat.one_mul, Nat.mul_one] at e
  generalize 2^k = b at *
  omega

/-- The exponential is never one product. The text proves that its rank is infinite. -/
theorem exp_not_sep (b : Nat) (hb : 2 ≤ b) : ¬ sep (fun n => 2^n) b := by
  intro h
  have e := h 1 0 (b+1) 1 (next hb (Nat.dvd_refl b)) (not_dvd_one hb)
  simp only [Nat.pow_one, Nat.pow_zero, Nat.one_mul, Nat.mul_one, ← Nat.pow_add] at e
  rw [← Nat.pow_succ] at e
  have e := (Nat.pow_right_inj (by decide : 1 < 2)).mp e
  have : b*(b+1) = b*b+b := Nat.mul_succ b b
  have := Nat.mul_le_mul_right b hb
  omega

#print axioms digit_sep
#print axioms digit_min
#print axioms quotient_not_sep
#print axioms clear_sep
#print axioms no_common_base
#print axioms exp_not_sep
end Remaining
