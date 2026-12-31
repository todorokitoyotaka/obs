/-! What the arithmetic and SKI bases in this folder really generate.
Core Lean only. Check with `lean Basis.lean`. -/

namespace Basis

/-! ## 1. S and K: every open term can be turned into a combinator -/

inductive Tm
  | S | K
  | v (n : Nat)
  | app (f a : Tm)
  deriving DecidableEq

infixl:80 " ⬝ " => Tm.app
open Tm

def I : Tm := S ⬝ K ⬝ K

inductive Red : Tm → Tm → Prop
  | refl (a) : Red a a
  | trans {a b c} : Red a b → Red b c → Red a c
  | k (a b) : Red (K ⬝ a ⬝ b) a
  | s (f g a) : Red (S ⬝ f ⬝ g ⬝ a) (f ⬝ a ⬝ (g ⬝ a))
  | app {f f' a a'} : Red f f' → Red a a' → Red (f ⬝ a) (f' ⬝ a')

def subst (n : Nat) (a : Tm) : Tm → Tm
  | v m => if m = n then a else v m
  | app f b => app (subst n a f) (subst n a b)
  | t => t

def lam (n : Nat) : Tm → Tm
  | v m => if m = n then I else K ⬝ v m
  | app f b => S ⬝ lam n f ⬝ lam n b
  | t => K ⬝ t

def occurs (n : Nat) : Tm → Bool
  | v m => m == n
  | app f b => occurs n f || occurs n b
  | _ => false

theorem red_I (a : Tm) : Red (I ⬝ a) a := .trans (.s K K a) (.k a _)

/-- Combinatory completeness: `lam n t` applied to `a` reduces to `t[a]`. -/
theorem lam_beta (n : Nat) (a t : Tm) : Red (lam n t ⬝ a) (subst n a t) := by
  induction t with
  | S => exact .k _ _
  | K => exact .k _ _
  | v m =>
    simp only [lam, subst]
    split
    · exact red_I a
    · exact .k _ _
  | app f b hf hb => exact .trans (.s _ _ _) (.app hf hb)

theorem lam_closed (n : Nat) (t : Tm) : occurs n (lam n t) = false := by
  induction t with
  | S => rfl
  | K => rfl
  | v m =>
    simp only [lam]
    split
    · rfl
    · rename_i h; simp [occurs, h]
  | app f b hf hb => simp [lam, occurs, hf, hb]

/-! ## 2. The fractions 2, 3/2, 1/3 on integers simulate a two-counter machine -/

/-- Multiply by `a/b` when `b` divides `x`. -/
def step (a b x : Nat) : Option Nat := if x % b = 0 then some (x / b * a) else none

def enc (a b : Nat) : Nat := 2 ^ a * 3 ^ b

theorem step_U (a b : Nat) : step 2 1 (enc a b) = some (enc (a+1) b) := by
  simp [step, enc, Nat.mod_one, Nat.pow_succ]; ac_rfl

theorem step_T (a b : Nat) : step 3 2 (enc (a+1) b) = some (enc a (b+1)) := by
  have e : enc (a+1) b = enc a b * 2 := by simp only [enc, Nat.pow_succ]; ac_rfl
  simp only [step, e, Nat.mul_mod_left, ite_true]
  rw [Nat.mul_div_cancel _ (by decide)]
  simp only [enc, Nat.pow_succ, Nat.mul_assoc]

theorem step_D (a b : Nat) : step 1 3 (enc a (b+1)) = some (enc a b) := by
  have e : enc a (b+1) = enc a b * 3 := by simp only [enc, Nat.pow_succ, Nat.mul_assoc]
  simp only [step, e, Nat.mul_mod_left, ite_true]
  rw [Nat.mul_div_cancel _ (by decide), Nat.mul_one]

theorem step_T_zero (b : Nat) : step 3 2 (enc 0 b) = none := by
  have : 3 ^ b % 2 = 1 := by
    induction b with
    | zero => rfl
    | succ b ih => rw [Nat.pow_succ]; omega
  simp [step, enc, this]

theorem step_D_zero (a : Nat) : step 1 3 (enc a 0) = none := by
  have : 2 ^ a % 3 = 1 ∨ 2 ^ a % 3 = 2 := by
    induction a with
    | zero => left; rfl
    | succ a ih => rw [Nat.pow_succ]; omega
  have h : ¬ 2 ^ a % 3 = 0 := by omega
  simp [step, enc, h]

/-- Counter instructions. `none` is the halting label. -/
inductive Instr
  | incA (next : Option Nat)
  | incB (next : Option Nat)
  | decA (pos zero : Option Nat)
  | decB (pos zero : Option Nat)

structure Conf where
  pc : Option Nat
  a : Nat
  b : Nat

def next (P : Nat → Instr) (c : Conf) : Conf :=
  match c.pc with
  | none => c
  | some l =>
    match P l with
    | .incA n => ⟨n, c.a + 1, c.b⟩
    | .incB n => ⟨n, c.a, c.b + 1⟩
    | .decA p z => if c.a = 0 then ⟨z, c.a, c.b⟩ else ⟨p, c.a - 1, c.b⟩
    | .decB p z => if c.b = 0 then ⟨z, c.a, c.b⟩ else ⟨p, c.a, c.b - 1⟩

/-- Sites of the integer machine: `(l, false)` is an entry, `(l, true)` its second half. -/
abbrev Site := Option (Nat × Bool)
def entry : Option Nat → Site := Option.map fun l => (l, false)

/-- `(a, b, yes, no)`. Every ratio is one of 2/1, 3/2, 1/3. -/
def code (P : Nat → Instr) : Nat × Bool → Nat × Nat × Site × Site
  | (l, false) =>
    match P l with
    | .incA n => (2, 1, entry n, none)
    | .incB _ => (2, 1, some (l, true), none)
    | .decA _ z => (3, 2, some (l, true), entry z)
    | .decB p z => (1, 3, entry p, entry z)
  | (l, true) =>
    match P l with
    | .incB n => (3, 2, entry n, none)
    | .decA p _ => (1, 3, entry p, none)
    | _ => (2, 1, none, none)

def tick (P : Nat → Instr) : Site × Nat → Site × Nat
  | (none, x) => (none, x)
  | (some l, x) =>
    let (a, b, yes, no) := code P l
    match step a b x with
    | some y => (yes, y)
    | none => (no, x)

def ticks (P : Nat → Instr) : Nat → Site × Nat → Site × Nat
  | 0, s => s
  | n+1, s => ticks P n (tick P s)

def embed (c : Conf) : Site × Nat := (entry c.pc, enc c.a c.b)

theorem ratios (P : Nat → Instr) (l : Nat × Bool) :
    ((code P l).1, (code P l).2.1) ∈ [(2, 1), (3, 2), (1, 3)] := by
  obtain ⟨l, b⟩ := l
  cases b <;> simp only [code] <;> split <;> simp

/-- One counter instruction costs one or two multiplications. -/
theorem simulate (P : Nat → Instr) (c : Conf) :
    ∃ n, 1 ≤ n ∧ n ≤ 2 ∧ ticks P n (embed c) = embed (next P c) := by
  obtain ⟨pc, a, b⟩ := c
  cases pc with
  | none => exact ⟨1, by decide, by decide, rfl⟩
  | some l =>
    cases h : P l with
    | incA n =>
      refine ⟨1, by decide, by decide, ?_⟩
      simp [ticks, tick, embed, entry, next, code, h, step_U]
    | incB n =>
      refine ⟨2, by decide, by decide, ?_⟩
      simp [ticks, tick, embed, entry, next, code, h, step_U, step_T]
    | decA p z =>
      cases a with
      | zero =>
        refine ⟨1, by decide, by decide, ?_⟩
        simp [ticks, tick, embed, entry, next, code, h, step_T_zero]
      | succ a =>
        refine ⟨2, by decide, by decide, ?_⟩
        simp [ticks, tick, embed, entry, next, code, h, step_T, step_D]
    | decB p z =>
      refine ⟨1, by decide, by decide, ?_⟩
      cases b with
      | zero => simp [ticks, tick, embed, entry, next, code, h, step_D_zero]
      | succ b => simp [ticks, tick, embed, entry, next, code, h, step_D]

theorem ticks_add (P : Nat → Instr) (m n : Nat) (s : Site × Nat) :
    ticks P (m + n) s = ticks P n (ticks P m s) := by
  induction m generalizing s with
  | zero => simp [ticks]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def nexts (P : Nat → Instr) : Nat → Conf → Conf
  | 0, c => c
  | n+1, c => nexts P n (next P c)

theorem simulate_run (P : Nat → Instr) (k : Nat) (c : Conf) :
    ∃ n, k ≤ n ∧ n ≤ 2 * k ∧ ticks P n (embed c) = embed (nexts P k c) := by
  induction k generalizing c with
  | zero => exact ⟨0, by omega, by omega, rfl⟩
  | succ k ih =>
    obtain ⟨m, h1, h2, e⟩ := simulate P c
    obtain ⟨n, h3, h4, e'⟩ := ih (next P c)
    exact ⟨m + n, by omega, by omega, by rw [ticks_add, e, e']; rfl⟩

def Halted (s : Site × Nat) : Prop := s.1 = none

theorem halted_mono (P : Nat → Instr) (s : Site × Nat) (m k : Nat) (h : Halted (ticks P m s)) :
    Halted (ticks P (m + k) s) := by
  rw [ticks_add]
  generalize ticks P m s = t at *
  obtain ⟨p, x⟩ := t
  have : p = none := h
  subst this
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- The integer machine halts exactly when the counter machine does. -/
theorem halts_iff (P : Nat → Instr) (c : Conf) :
    (∃ n, Halted (ticks P n (embed c))) ↔ ∃ k, (nexts P k c).pc = none := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨m, h1, _, e⟩ := simulate_run P n c
    refine ⟨n, ?_⟩
    have h2 := halted_mono P (embed c) n (m - n) h
    rw [Nat.add_sub_cancel' h1, e] at h2
    have : entry (nexts P n c).pc = none := h2
    cases h3 : (nexts P n c).pc with
    | none => rfl
    | some l => rw [h3] at this; simp [entry] at this
  · rintro ⟨k, h⟩
    obtain ⟨n, _, _, e⟩ := simulate_run P k c
    exact ⟨n, by rw [e]; show entry _ = none; rw [h]; rfl⟩

/-! ## 3. The polynomial gate `a*b - c` alone is not universal -/

inductive Poly
  | x | one
  | gate (a b c : Poly)

def Poly.eval (n : Int) : Poly → Int
  | .x => n
  | .one => 1
  | .gate a b c => a.eval n * b.eval n - c.eval n

/-- Every gate program respects congruences. -/
theorem gate_congr (p : Poly) (m n k : Int) : (m : Int) ∣ p.eval (n + m * k) - p.eval n := by
  induction p with
  | x => exact ⟨k, by simp only [Poly.eval]; omega⟩
  | one => exact ⟨0, by simp [Poly.eval]⟩
  | gate a b c ha hb hc =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨s, hs⟩ := hb
    obtain ⟨t, ht⟩ := hc
    refine ⟨r * b.eval (n + m * k) + a.eval n * s - t, ?_⟩
    simp only [Poly.eval]
    generalize a.eval (n + m*k) = A at *
    generalize b.eval (n + m*k) = B at *
    generalize c.eval (n + m*k) = C at *
    generalize a.eval n = a0 at *
    generalize b.eval n = b0 at *
    generalize c.eval n = c0 at *
    have e1 : A = a0 + m * r := by omega
    have e2 : B = b0 + m * s := by omega
    have e3 : C = c0 + m * t := by omega
    subst e1 e2 e3
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub]
    have : m * (r * b0) = m * r * b0 := by ac_rfl
    have : m * (r * (m * s)) = m * r * (m * s) := by ac_rfl
    have : m * (a0 * s) = a0 * (m * s) := by ac_rfl
    omega

/-- Even halving is out of reach. -/
theorem no_halving : ¬ ∃ p : Poly, ∀ n : Int, p.eval n = n / 2 := by
  rintro ⟨p, h⟩
  have := gate_congr p 2 0 1
  rw [h, h] at this
  revert this; decide

#print axioms lam_beta
#print axioms halts_iff
#print axioms no_halving
end Basis
