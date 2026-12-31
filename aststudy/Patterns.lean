import unit.Unit

/-! One reducer for each pair of AST patterns, with inputs and outputs encoded
    as Unit2 numerals. The statement concerns the result on all inputs. -/
namespace Patterns
open Unit2

theorem increment : ∃ F, ∀ n, Red (op F (num n)) (num (n+1)) ∧
    Red (op F (num n)) (num (1+n)) := by
  exact ⟨suc, fun n => ⟨.refl _, by rw [Nat.add_comm 1 n]; exact .refl _⟩⟩

theorem mask (k : Nat) : ∃ F,
    (∀ v, Red (op F (plus v (2^k))) (op F v)) ∧
    (∀ n, Red (op F (num n)) (num (n % 2^k)) ∧
          Red (op F (num n)) (num (n &&& (2^k - 1)))) := by
  obtain ⟨F, period, run⟩ := periodic ((List.range (2^k)).map num) (by
    simp only [List.length_map, List.length_range]
    exact Nat.two_pow_pos _)
  simp only [List.length_map, List.length_range] at period
  refine ⟨F, period, fun n => ?_⟩
  have h := run n
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range] at h
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨h, h⟩

theorem rounding (n : Nat) :
    (110*n + 50) / 100 = (11*n + 5) / 10 ∧
    (11*n + 5) / 10 = n + (n+5) / 10 := by omega

/-- The ten non-singleton classes in the pinned corpus, on all naturals. -/
theorem all_shared (n : Nat) :
    n + 1 = 1 + n ∧ 2 * n = n * 2 ∧ n * n = n^2 ∧ n % 2 = n &&& 1 ∧
    4*n = n*4 ∧ (110*n+50)/100 = (11*n+5)/10 ∧ (11*n+5)/10 = n+(n+5)/10 ∧
    1+4*n = 4*n+1 ∧ 110*n = n*110 ∧ n+1+3 = n+4 ∧ n/4 = n >>> 2 := by
  exact ⟨Nat.add_comm _ _, Nat.mul_comm _ _, (Nat.pow_two n).symm,
    (Nat.and_one_is_mod n).symm, Nat.mul_comm _ _, (rounding n).1, (rounding n).2,
    Nat.add_comm _ _, Nat.mul_comm _ _, Nat.add_assoc _ _ _, (Nat.shiftRight_eq_div_pow n 2).symm⟩

theorem exponential (n : Nat) : 1 <<< n = op n 0 ∧ op n 0 = 2^n := by
  simp [op, Nat.shiftLeft_eq]

theorem same_summary_different_terms (n : Nat) :
    n % 4 ≠ (n + 2) % 4 := by omega

/- The parameter x disappears in the K step, for every input z. -/
theorem identity_family (x z : Nat) : Red (op (op (4*x+3) 1) z) z :=
  .trans (.s x 1 z) (.k z _)

open Unit2.Tree
def identityTree (x : Tree) := app (app leaf (app leaf x)) (app leaf leaf)

theorem normal_identity {x t : Tree} (hx : ∀ {y}, Star x y → y = x)
    (h : Star (identityTree x) t) : t = identityTree x := by
  induction h with
  | refl => rfl
  | tail _ p ih =>
    subst ih
    obtain ⟨u, v, rfl, hu, hv⟩ := par_s p
    rw [hx (.tail (.refl _) hu), normal_one (.tail (.refl _) hv)]
    rfl

theorem distinct_identities :
    (∀ z, Red (op 24 z) z ∧ Red (op 384 z) z) ∧
    ¬ ∃ d, Red 24 d ∧ Red 384 d := by
  refine ⟨fun z => ⟨identity_family 0 z, identity_family 1 z⟩, ?_⟩
  rintro ⟨d, h, k⟩
  obtain ⟨t, rfl⟩ := code_surj d
  have a := normal_identity normal_zero (lift h (identityTree leaf) t rfl rfl)
  have b := normal_identity normal_one (lift k (identityTree (app leaf leaf)) t rfl rfl)
  rw [a] at b
  cases b

#print axioms all_shared
#print axioms distinct_identities
#print axioms same_summary_different_terms
#print axioms mask
#print axioms increment
#print axioms rounding
#print axioms exponential
end Patterns
