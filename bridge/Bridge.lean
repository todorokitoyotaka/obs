/-! Finite tests that decide a bridge between two rounding programs.
Core Lean only. Check with `lean Bridge.lean`. -/

namespace Obs

/-! ## 1. A function with a known period and slope is fixed by D+1 values -/

theorem shift_mul (g : Int → Int) (D : Int) (h : ∀ x, g (x + D) = g x) :
    ∀ (k : Int) (x : Int), g (x + D * k) = g x := by
  have up : ∀ (n : Nat) (x : Int), g (x + D * n) = g x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have e : x + D * ((n + 1 : Nat) : Int) = (x + D * n) + D := by
        rw [Int.natCast_succ, Int.mul_add]; omega
      rw [e, h, ih]
  intro k x
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact up n x
  · have := up n (x + D * -(n : Int))
    rw [Int.mul_neg] at this ⊢
    rw [← this]; congr 1; omega

theorem periodic_zero (g : Int → Int) (D : Int) (hD : 0 < D)
    (h : ∀ x, g (x + D) = g x) (z : ∀ x, 0 ≤ x → x < D → g x = 0) : ∀ x, g x = 0 := by
  intro x
  have e : x % D + D * (x / D) = x := Int.emod_add_mul_ediv x D
  rw [← e, shift_mul g D h]
  exact z _ (Int.emod_nonneg x (by omega)) (Int.emod_lt_of_pos x hD)

/-- Linear case: `D+1` consecutive agreements suffice, whatever the two slopes. -/
theorem agree_linear (f g : Int → Int) (D c c' : Int) (hD : 0 < D)
    (hf : ∀ x, f (x + D) = f x + c) (hg : ∀ x, g (x + D) = g x + c')
    (t : ∀ x, 0 ≤ x → x ≤ D → f x = g x) : ∀ x, f x = g x := by
  have h0 := t 0 (by omega) (by omega)
  have hDD := t D (by omega) (by omega)
  have a := hf 0
  have b := hg 0
  rw [Int.zero_add] at a b
  have hc : c = c' := by omega
  intro x
  have := periodic_zero (fun x => f x - g x) D hD
    (by intro x; show f (x + D) - g (x + D) = f x - g x; rw [hf, hg]; omega)
    (by intro x h1 h2; show f x - g x = 0; have := t x h1 (by omega); omega) x
  have : f x - g x = 0 := this
  omega

def delta (D : Int) (g : Int → Int) : Int → Int := fun x => g (x + D) - g x
def deltas (D : Int) : Nat → (Int → Int) → (Int → Int)
  | 0, g => g
  | n + 1, g => deltas D n (delta D g)

/-- Degree `d`: the `(d+1)`-st difference vanishes, so `D(d+1)` zeros suffice. -/
theorem zero_of_degree (D : Int) (hD : 0 < D) : ∀ (d : Nat) (g : Int → Int),
    (∀ x, deltas D (d + 1) g x = 0) →
    (∀ x, 0 ≤ x → x < D * (d + 1 : Nat) → g x = 0) → ∀ x, g x = 0 := by
  intro d
  induction d with
  | zero =>
    intro g h z
    refine periodic_zero g D hD (fun x => ?_) (fun x a b => z x a (by simpa using b))
    have : g (x + D) - g x = 0 := h x
    omega
  | succ d ih =>
    intro g h z
    have e : D * ((d + 1 + 1 : Nat) : Int) = D * ((d + 1 : Nat) : Int) + D := by
      rw [Int.natCast_succ (d + 1), Int.mul_add]; omega
    have pos : 0 ≤ D * ((d + 1 : Nat) : Int) := Int.mul_nonneg (by omega) (by omega)
    have dz := ih (delta D g) h (by
      intro x a b
      show g (x + D) - g x = 0
      have p := z x a (by omega)
      have q := z (x + D) (by omega) (by omega)
      omega)
    refine periodic_zero g D hD (fun x => ?_) (fun x a b => z x a (by omega))
    have : g (x + D) - g x = 0 := dz x
    omega

/-! ## 2. Reading period and slope off the program text -/

inductive Mode | floor | ceil | halfUp | halfEven
  deriving DecidableEq

def rnd : Mode → Int → Int → Int
  | .floor, n, m => n / m
  | .ceil, n, m => -((-n) / m)
  | .halfUp, n, m => (2 * n + m) / (2 * m)
  | .halfEven, n, m =>
    let q := n / m
    let r := n % m
    if 2 * r < m then q else if m < 2 * r then q + 1 else if q % 2 = 0 then q else q + 1

/-- The only fact about rounding that the bound uses. -/
theorem rnd_shift (k : Mode) (n m t : Int) (hm : 0 < m) :
    rnd k (n + m * (2 * t)) m = rnd k n m + 2 * t := by
  have hm' : m ≠ 0 := by omega
  cases k with
  | floor => exact Int.add_mul_ediv_left n (2 * t) hm'
  | ceil =>
    show -((-(n + m * (2 * t))) / m) = -((-n) / m) + 2 * t
    have e : -(n + m * (2 * t)) = -n + m * (-(2 * t)) := by rw [Int.mul_neg]; omega
    rw [e, Int.add_mul_ediv_left _ _ hm']; omega
  | halfUp =>
    show (2 * (n + m * (2 * t)) + m) / (2 * m) = (2 * n + m) / (2 * m) + 2 * t
    have e : 2 * (n + m * (2 * t)) + m = (2 * n + m) + (2 * m) * (2 * t) := by
      rw [Int.mul_assoc 2 m]; omega
    rw [e, Int.add_mul_ediv_left _ _ (by omega)]
  | halfEven =>
    simp only [rnd]
    rw [Int.add_mul_ediv_left _ _ hm', Int.add_mul_emod_self_left]
    have : (n / m + 2 * t) % 2 = n / m % 2 := by omega
    rw [this]
    repeat' split
    all_goals omega

inductive Expr
  | var (i : Nat)
  | const (n : Int)
  | add (a b : Expr)
  | smul (c : Int) (a : Expr)
  | rnd (k : Mode) (a : Expr) (m : Nat)

abbrev Env := Nat → Int
def Env.shift (v : Env) (i : Nat) (D : Int) : Env := fun j => if j = i then v j + D else v j

def Expr.eval (v : Env) : Expr → Int
  | .var i => v i
  | .const n => n
  | .add a b => a.eval v + b.eval v
  | .smul c a => c * a.eval v
  | .rnd k a m => Obs.rnd k (a.eval v) (m + 1 : Nat)     -- the divisor is m+1 > 0

/-- (period, slope) in variable `i`. No execution, no tie rule. -/
def Expr.level (i : Nat) : Expr → Nat × Int
  | .var j => (1, if j = i then 1 else 0)
  | .const _ => (1, 0)
  | .add a b =>
    let (D, c) := a.level i
    let (E, e) := b.level i
    let L := Nat.lcm D E
    (L, c * (L / D : Nat) + e * (L / E : Nat))
  | .smul k a => let (D, c) := a.level i; (D, k * c)
  | .rnd _ a m =>
    let (D, c) := a.level i
    let g := Nat.gcd (2 * (m + 1)) c.natAbs
    (D * (2 * (m + 1) / g), 2 * (c / (g : Int)))

def Law (f : Env → Int) (i D : Nat) (c : Int) : Prop := ∀ v, f (v.shift i D) = f v + c

theorem shift_zero (v : Env) (i : Nat) : v.shift i 0 = v := by
  funext j; simp [Env.shift]

theorem shift_add (v : Env) (i : Nat) (a b : Int) : (v.shift i a).shift i b = v.shift i (a + b) := by
  funext j; unfold Env.shift; split <;> omega

theorem Law.times {f : Env → Int} {i D : Nat} {c : Int} (h : Law f i D c) (k : Nat) :
    Law f i (D * k) (c * k) := by
  induction k with
  | zero => intro v; simp [shift_zero]
  | succ k ih =>
    intro v
    have e : ((D * (k + 1) : Nat) : Int) = ((D * k : Nat) : Int) + (D : Int) := by
      rw [Nat.mul_succ]; omega
    rw [e, ← shift_add, h, ih, Int.natCast_succ, Int.mul_add]; omega

theorem level_sound (i : Nat) : ∀ e : Expr,
    0 < (e.level i).1 ∧ Law (fun v => e.eval v) i (e.level i).1 (e.level i).2 := by
  intro e
  induction e with
  | var j =>
    refine ⟨by simp [Expr.level], fun v => ?_⟩
    simp only [Expr.level, Expr.eval, Env.shift]; split <;> omega
  | const n => exact ⟨by simp [Expr.level], fun v => by simp [Expr.level, Expr.eval]⟩
  | add a b iha ihb =>
    obtain ⟨pa, ha⟩ := iha
    obtain ⟨pb, hb⟩ := ihb
    refine ⟨Nat.lcm_pos pa pb, fun v => ?_⟩
    have ea := ha.times (Nat.lcm (a.level i).1 (b.level i).1 / (a.level i).1) v
    have eb := hb.times (Nat.lcm (a.level i).1 (b.level i).1 / (b.level i).1) v
    rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)] at ea
    rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)] at eb
    simp only [Expr.level, Expr.eval]
    rw [ea, eb]; omega
  | smul k a ih =>
    refine ⟨ih.1, fun v => ?_⟩
    have := ih.2 v
    simp only [Expr.level, Expr.eval] at *
    rw [this, Int.mul_add]
  | rnd k a m ih =>
    obtain ⟨pa, ha⟩ := ih
    generalize hD : (a.level i).1 = D at *
    generalize hc : (a.level i).2 = c at *
    have gpos : 0 < Nat.gcd (2 * (m + 1)) c.natAbs := Nat.gcd_pos_of_pos_left _ (by omega)
    have gd : Nat.gcd (2 * (m + 1)) c.natAbs ∣ 2 * (m + 1) := Nat.gcd_dvd_left _ _
    have gc : ((Nat.gcd (2 * (m + 1)) c.natAbs : Nat) : Int) ∣ c :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    simp only [Expr.level, Expr.eval, hD, hc]
    generalize Nat.gcd (2 * (m + 1)) c.natAbs = g at *
    obtain ⟨M, hM⟩ := gd
    obtain ⟨t, ht⟩ := gc
    have q1 : 2 * (m + 1) / g = M := by rw [hM]; exact Nat.mul_div_cancel_left M gpos
    have q2 : c / (g : Int) = t := by rw [ht]; exact Int.mul_ediv_cancel_left t (by omega)
    rw [q1, q2]
    have Mpos : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · rw [h] at hM; omega
      · exact h
    refine ⟨Nat.mul_pos pa Mpos, fun v => ?_⟩
    have := ha.times M v
    show Obs.rnd k (a.eval (v.shift i (D * M : Nat))) _ = _
    rw [this]
    have e : c * (M : Int) = ((m + 1 : Nat) : Int) * (2 * t) := by
      have h2 : (2 * ((m + 1 : Nat) : Int)) = (g : Int) * (M : Int) := by exact_mod_cast hM
      calc c * (M : Int) = ((g : Int) * M) * t := by rw [ht]; ac_rfl
        _ = _ := by rw [← h2]; ac_rfl
    rw [e]
    exact rnd_shift k _ _ t (by omega)

/-! ## 3. The bridge: a finite check gives a statement about every integer -/

structure Bridge (A B O : Type) where
  obsA : A → O
  obsB : B → O
  to : A → B
  preserves : ∀ a, obsB (to a) = obsA a

def bound (a b : Expr) (i : Nat) : Nat := Nat.lcm (a.level i).1 (b.level i).1

theorem law_lcm (a b : Expr) (i : Nat) :
    (∃ c, Law (fun v => a.eval v) i (bound a b i) c) ∧
    (∃ c, Law (fun v => b.eval v) i (bound a b i) c) ∧ 0 < bound a b i := by
  obtain ⟨pa, ha⟩ := level_sound i a
  obtain ⟨pb, hb⟩ := level_sound i b
  refine ⟨⟨(a.level i).2 * (bound a b i / (a.level i).1 : Nat), ?_⟩,
    ⟨(b.level i).2 * (bound a b i / (b.level i).1 : Nat), ?_⟩, Nat.lcm_pos pa pb⟩
  · have := ha.times (bound a b i / (a.level i).1)
    rwa [show (a.level i).1 * (bound a b i / (a.level i).1) = bound a b i from
      Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)] at this
  · have := hb.times (bound a b i / (b.level i).1)
    rwa [show (b.level i).1 * (bound a b i / (b.level i).1) = bound a b i from
      Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)] at this

/-- One variable moves freely while the others stay fixed. -/
theorem agree_axis (a b : Expr) (i : Nat) (v : Env)
    (t : ∀ k : Nat, k ≤ bound a b i → a.eval (v.shift i k) = b.eval (v.shift i k)) :
    ∀ x : Int, a.eval (v.shift i x) = b.eval (v.shift i x) := by
  obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩, pos⟩ := law_lcm a b i
  refine agree_linear (fun x => a.eval (v.shift i x)) (fun x => b.eval (v.shift i x))
    (bound a b i) c c' (by omega) (fun x => ?_) (fun x => ?_) (fun x h1 h2 => ?_)
  · show a.eval (v.shift i (x + _)) = _
    rw [← shift_add]; exact hc _
  · show b.eval (v.shift i (x + _)) = _
    rw [← shift_add]; exact hc' _
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    exact t k (by omega)

def env2 (x y : Int) : Env := fun j => if j = 0 then x else if j = 1 then y else 0

theorem env2_x (x y : Int) : (env2 0 y).shift 0 x = env2 x y := by
  funext j; unfold Env.shift env2; split <;> simp_all
theorem env2_y (x y : Int) : (env2 x 0).shift 1 y = env2 x y := by
  funext j; unfold Env.shift env2; split <;> simp_all

def check2 (a b : Expr) : Bool :=
  (List.range (bound a b 0 + 1)).all fun x =>
    (List.range (bound a b 1 + 1)).all fun y => a.eval (env2 x y) == b.eval (env2 x y)

theorem check2_sound (a b : Expr) (h : check2 a b = true) :
    ∀ x y : Int, a.eval (env2 x y) = b.eval (env2 x y) := by
  have grid : ∀ x y : Nat, x ≤ bound a b 0 → y ≤ bound a b 1 →
      a.eval (env2 x y) = b.eval (env2 x y) := by
    intro x y hx hy
    simp only [check2, List.all_eq_true, List.mem_range] at h
    exact eq_of_beq (h x (by omega) y (by omega))
  have rows : ∀ (y : Nat), y ≤ bound a b 1 → ∀ x : Int, a.eval (env2 x y) = b.eval (env2 x y) := by
    intro y hy x
    have := agree_axis a b 0 (env2 0 y) (fun k hk => by rw [env2_x]; exact grid k y hk hy) x
    rwa [env2_x] at this
  intro x y
  have := agree_axis a b 1 (env2 x 0) (fun k hk => by rw [env2_y]; exact rows k hk x) y
  rwa [env2_y] at this

/-- A passed check fills the `preserves` field of the original sketch. -/
def bridge (a b : Expr) (h : check2 a b = true) : Bridge (Int × Int) (Int × Int) Int where
  obsA p := a.eval (env2 p.1 p.2)
  obsB p := b.eval (env2 p.1 p.2)
  to := id
  preserves p := (check2_sound a b h p.1 p.2).symm

/-! ## 4. Concrete tax programs -/

abbrev x := Expr.var 0
abbrev y := Expr.var 1

/-- round(1.10 x), half up, two ways. -/
def total : Expr := .rnd .halfUp (.smul 110 x) 99
def split : Expr := .add x (.rnd .floor (.add (.smul 10 x) (.const 50)) 99)

theorem total_eq_split : ∀ p q : Int, total.eval (env2 p q) = split.eval (env2 p q) :=
  check2_sound _ _ (by decide +kernel)

def taxBridge := bridge total split (by decide +kernel)

/-- The same statement without the embedding. -/
theorem tax_plain (n : Int) : (2 * (110 * n) + 100) / (2 * 100) = n + (10 * n + 50) / 100 :=
  total_eq_split n 0

/-- Half-even is a different function. -/
def banker : Expr := .rnd .halfEven (.smul 110 x) 99
theorem banker_differs : total.eval (env2 15 0) = 17 ∧ banker.eval (env2 15 0) = 16 := by
  decide +kernel

/-- Tax per line and tax per invoice are different functions of two prices. -/
def perLine : Expr := .add (.rnd .floor (.smul 10 x) 99) (.rnd .floor (.smul 10 y) 99)
def perBill : Expr := .rnd .floor (.smul 10 (.add x y)) 99
theorem invoice_differs : perLine.eval (env2 5 5) = 0 ∧ perBill.eval (env2 5 5) = 1 := by
  decide +kernel

/-- Rounding whole-yen lines before a whole-yen total changes nothing. -/
def mixed : Expr := .rnd .halfEven (.add (.smul 100 x) (.smul 10 y)) 99
def mixed' : Expr := .add x (.rnd .halfEven (.smul 10 y) 99)
/-- False for half-even: adding an odd integer moves the tie. -/
theorem halfEven_not_translation :
    mixed.eval (env2 1 5) = 2 ∧ mixed'.eval (env2 1 5) = 1 := by decide +kernel

#print axioms tax_plain
#print axioms zero_of_degree
#print axioms taxBridge
#eval (bound total split 0, bound total split 1)
end Obs
