import Std

namespace Differences

def diff (q u n : Nat) : Int := ↑(u*n % q) - ↑(n % q)

def sign (h x : Int) : Prop := x = 0 ∨ x = h ∨ x = -h

def good (q u : Nat) : Prop :=
  (∀ n, sign (↑u-1) (diff q u n)) ∧
  ∀ a b, diff q u (a*b) * (↑u-1) = diff q u a * diff q u b

private theorem necessary (q u : Nat) (hu : 2 ≤ u) (hq : u < q) (hg : good q u) :
    (q = 3 ∧ u = 2) ∨ q = 2*(u-1) := by
  have h := hg.1 2
  unfold sign diff at h
  rw [Nat.mod_eq_of_lt (show 2 < q by omega)] at h
  by_cases hlt : u*2 < q
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : u*2 ≥ q),
        Nat.mod_eq_of_lt (by omega : u*2-q < q)] at h
    by_cases he : q = 6 ∧ u = 3
    · obtain ⟨rfl, rfl⟩ := he
      exact False.elim ((by decide : ¬ (diff 6 3 4 = 0 ∨ diff 6 3 4 = 2 ∨
          diff 6 3 4 = -2)) (hg.1 4))
    omega

private theorem odd (h n : Nat) (ho : n%2 = 1) (hn : n < 2*h) :
    diff (2*h) (h+1) n = if n < h then (↑h : Int) else -↑h := by
  have he : (h+1)*n = (n+h) + (2*h)*(n/2) := by
    calc
      _ = n + h*n := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ = n + h*(1 + 2*(n/2)) := by
        conv => lhs; rhs; rhs; rw [show n = 1 + 2*(n/2) by omega]
      _ = _ := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm h 2, Nat.add_assoc]
  unfold diff
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
  split
  · rw [Nat.mod_eq_of_lt (by omega : n+h < 2*h)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : n+h ≥ 2*h),
        Nat.mod_eq_of_lt (by omega : n+h-2*h < 2*h)]
    omega

private theorem bound (h : Nat) (hg : good (2*h) (h+1)) : h < 6 := by
  by_cases hh : h < 6
  · exact hh
  let k := 2*(h/4)+1
  have hk : k%2 = 1 ∧ k < h ∧ h ≤ 3*k ∧ 3*k < 2*h := by unfold k; omega
  have e := hg.2 3 k
  rw [odd h (3*k) (by omega) hk.2.2.2, ite_eq_right (by omega),
      odd h 3 (by decide) (by omega), ite_eq_left (by omega),
      odd h k hk.1 (by omega), ite_eq_left hk.2.1, show (↑(h+1) : Int) - 1 = ↑h by omega,
      Int.neg_mul] at e
  have hp := Int.mul_pos (by omega : (0 : Int) < ↑h) (by omega : (0 : Int) < ↑h)
  omega

private theorem reduce (q u n : Nat) : diff q u (n % q) = diff q u n := by
  unfold diff
  rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem sufficient (q u : Nat)
    (hs : ∀ n : Fin q, sign (↑u-1) (diff q u n.val))
    (hm : ∀ a b : Fin q, diff q u (a.val*b.val) * (↑u-1) =
       diff q u a.val * diff q u b.val) (hq : 0 < q) : good q u := by
  constructor
  · intro n
    rw [← reduce q u n]
    exact hs ⟨_, Nat.mod_lt _ hq⟩
  · intro a b
    have e := hm ⟨a%q, Nat.mod_lt _ hq⟩ ⟨b%q, Nat.mod_lt _ hq⟩
    simp only [reduce] at e
    rw [← reduce q u (a*b), Nat.mul_mod, reduce]
    exact e

theorem classification (q u : Nat) (hu : 2 ≤ u) (hq : u < q) :
    good q u ↔ (q = 3 ∧ u = 2) ∨ (q = 4 ∧ u = 3) ∨ (q = 8 ∧ u = 5) := by
  constructor
  · intro hg
    rcases necessary q u hu hq hg with h | h
    · exact Or.inl h
    · subst q
      have he : good (2*(u-1)) (u-1+1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ u)]
      have hb := bound (u-1) he
      have he' := hg.2 3 3
      by_cases h4 : u = 4
      · subst u
        exact False.elim ((by decide : ¬ (diff 6 4 (3*3) * 3 = diff 6 4 3 * diff 6 4 3)) he')
      by_cases h6 : u = 6
      · subst u
        exact False.elim ((by decide : ¬ (diff 10 6 (3*3) * 5 = diff 10 6 3 * diff 10 6 3)) he')
      omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
      apply sufficient <;> first | (unfold sign; decide) | decide

#print axioms classification
end Differences
