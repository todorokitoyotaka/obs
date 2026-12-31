/- Periodic programs and the two coefficient observations. Lean core only. -/
namespace SignSearch

-- Eight sign bits on the odd residues. Even residues always give 0.
def signed (mask n : Nat) : Int :=
  if n % 2 = 0 then 0
  else if (mask >>> (n % 16 / 2)) &&& 1 = 0 then 1 else -1

def passes (m : Nat) : Bool :=
  signed m 1 == 1 && (List.range 16).all fun a =>
    (List.range 16).all fun b => signed m (a*b) == signed m a * signed m b

def hits := (List.range 256).filter passes

def natCut (n : Nat) := (n % 2) * (2 - n % 4)
def intCut (n : Nat) : Int := Int.ofNat (n % 2) * (2 - Int.ofNat (n % 4))
def quadratic (c n : Int) := n*n+c

theorem periodic (m n : Nat) : signed m n = signed m (n % 16) := by
  unfold signed
  rw [show n % 16 % 2 = n % 2 by omega, Nat.mod_mod]

theorem multiplicative (m : Nat) (hm : passes m = true) (a b : Nat) :
    signed m (a*b) = signed m a * signed m b := by
  simp only [passes, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hm
  have h := hm.2 (a%16) (Nat.mod_lt _ (by decide)) (b%16) (Nat.mod_lt _ (by decide))
  rw [periodic m (a*b), Nat.mul_mod, ← periodic m ((a%16)*(b%16)), h,
      ← periodic m a, ← periodic m b]

-- The divisibility bits coincide for every input and every modulus.
theorem sameObs (m k n : Nat) (d : Int) : d ∣ signed m n ↔ d ∣ signed k n := by
  unfold signed
  split
  · exact Iff.rfl
  · split <;> split <;> simp

theorem nat_not_multiplicative : natCut (3*3) ≠ natCut 3 * natCut 3 := by decide

theorem intCut_eq (n : Nat) : intCut n = signed 170 n := by
  rw [periodic]
  have hp : intCut n = intCut (n%16) := by
    unfold intCut
    rw [show n % 16 % 2 = n % 2 by omega, show n % 16 % 4 = n % 4 by omega]
  rw [hp]
  exact (show ∀ i : Fin 16, intCut i.val = signed 170 i.val by decide)
    ⟨n%16, Nat.mod_lt _ (by decide)⟩

theorem natCut_eq (n : Nat) :
    2 * Int.ofNat (natCut n) = Int.ofNat (n%2) + intCut n := by
  have aux : ∀ i : Fin 4, 2 * Int.ofNat (natCut i.val) =
      Int.ofNat (i.val%2) + intCut i.val := by decide
  have h := aux ⟨n%4, Nat.mod_lt _ (by decide)⟩
  simp only [natCut, intCut, show n % 4 % 2 = n % 2 by omega, Nat.mod_mod] at h
  exact h

-- Standard supplementary laws on odd numbers, written with an explicit
-- parity test on the exponent of -1. No hardcoded residue tables.
def minusOne (n : Nat) : Int :=
  if n % 2 = 0 then 0 else if ((n-1)/2) % 2 = 0 then 1 else -1

def two (n : Nat) : Int :=
  if n % 2 = 0 then 0 else if ((n*n-1)/8) % 2 = 0 then 1 else -1

theorem laws (n : Nat) :
    signed 0 n = Int.ofNat (n%2) ∧ signed 170 n = minusOne n ∧
    signed 102 n = two n ∧ signed 204 n = minusOne n * two n := by
  have hm : minusOne n = minusOne (n%16) := by
    unfold minusOne
    repeat' first | rfl | omega | split
  have ht : two n = two (n%16) := by
    have hh : n*n % 16 = (n%16 * (n%16)) % 16 := Nat.mul_mod _ _ _
    have pos : n % 2 ≠ 0 → 0 < n*n ∧ 0 < n%16 * (n%16) := by
      intro h
      exact ⟨Nat.mul_pos (by omega) (by omega), Nat.mul_pos (by omega) (by omega)⟩
    unfold two
    repeat' first | rfl | omega | split
  have aux : ∀ r : Fin 16, signed 0 r = Int.ofNat (r.val % 2) ∧
      signed 170 r = minusOne r ∧ signed 102 r = two r ∧
      signed 204 r = minusOne r * two r := by decide
  rw [periodic 0 n, periodic 170 n, periodic 102 n, periodic 204 n,
      hm, ht, show n % 2 = n % 16 % 2 by omega]
  exact aux ⟨n%16, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checked : hits = [0, 102, 170, 204] := by decide

#print axioms laws
#print axioms periodic
#print axioms multiplicative
#print axioms sameObs
#print axioms intCut_eq
#print axioms natCut_eq
#print axioms checked

def emit : IO Unit := do
  for m in hits do
    IO.println s!"HIT {m} {(List.range 16).map (signed m)}"
  IO.println s!"NAT {(List.range 16).map natCut}"
  IO.println s!"INT {(List.range 16).map intCut}"
  for c in [1, -2, 2] do
    IO.println s!"QUAD {c} {(List.range 1200).map (fun n => quadratic c (Int.ofNat n))}"

#eval emit
end SignSearch
