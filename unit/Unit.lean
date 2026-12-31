/-! One generator, one arithmetic operation, two rules.
Core Lean only. Check with `lean Unit.lean`. -/

namespace Unit2

/-- Application on the natural numbers. -/
def op (f x : Nat) : Nat := 2 ^ f * (2 * x + 1)

/-! ## 1. Every natural number is built from 0 in exactly one way -/

inductive Tree
  | leaf
  | app (f x : Tree)
  deriving DecidableEq

open Tree

def code : Tree → Nat
  | leaf => 0
  | app f x => op (code f) (code x)

theorem op_pos (f x : Nat) : 0 < op f x := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)

theorem op_succ (f x : Nat) : op (f+1) x = 2 * op f x := by
  simp only [op, Nat.pow_succ]; ac_rfl

theorem op_zero (x : Nat) : op 0 x = 2 * x + 1 := by simp [op]

theorem op_inj : ∀ {f g x y : Nat}, op f x = op g y → f = g ∧ x = y := by
  intro f
  induction f with
  | zero =>
    intro g x y h
    cases g with
    | zero => rw [op_zero, op_zero] at h; omega
    | succ g => rw [op_zero, op_succ] at h; omega
  | succ f ih =>
    intro g x y h
    cases g with
    | zero => rw [op_zero, op_succ] at h; omega
    | succ g =>
      rw [op_succ, op_succ] at h
      have := ih (show op f x = op g y by omega)
      omega

theorem op_surj : ∀ n : Nat, 0 < n → ∃ f x, op f x = n ∧ f < n ∧ x < n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · obtain ⟨f, x, h1, h2, h3⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨f+1, x, by rw [op_succ, h1]; omega, by omega, by omega⟩
    · exact ⟨0, n/2, by rw [op_zero]; omega, by omega, by omega⟩

theorem code_inj : ∀ {s t : Tree}, code s = code t → s = t := by
  intro s
  induction s with
  | leaf =>
    intro t h
    cases t with
    | leaf => rfl
    | app f x => have := op_pos (code f) (code x); simp only [code] at h; omega
  | app f x hf hx =>
    intro t h
    cases t with
    | leaf => have := op_pos (code f) (code x); simp only [code] at h; omega
    | app g y =>
      have := op_inj (show op (code f) (code x) = op (code g) (code y) from h)
      rw [hf this.1, hx this.2]

theorem code_surj : ∀ n : Nat, ∃ t, code t = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · exact ⟨leaf, h.symm⟩
    · obtain ⟨f, x, e, hf, hx⟩ := op_surj n h
      obtain ⟨s, hs⟩ := ih f hf
      obtain ⟨t, ht⟩ := ih x hx
      exact ⟨app s t, by simp only [code, hs, ht, e]⟩

/-! ## 2. Two rules, read off the 2-adic valuation -/

inductive Red : Nat → Nat → Prop
  | refl (a) : Red a a
  | trans {a b c} : Red a b → Red b c → Red a c
  | k (y z) : Red (op (op 1 y) z) y
  | s (x y z) : Red (op (op (4*x+3) y) z) (op (op y z) (op x z))
  | app {f g x y} : Red f g → Red x y → Red (op f x) (op g y)

theorem one_eq : op 0 0 = 1 := rfl
theorem stem_eq (x : Nat) : op 0 (op 0 x) = 4*x+3 := by rw [op_zero, op_zero]; omega
/-- A number is a K-redex when its 2-adic valuation is 2 mod 4. -/
theorem k_shape (y z : Nat) : op (op 1 y) z = 2 ^ (4*y+2) * (2*z+1) := by
  have : op 1 y = 4*y+2 := by simp only [op]; omega
  rw [this]; rfl
/-- It is an S-redex when the valuation of its valuation is 3 mod 4. -/
theorem s_shape (x y z : Nat) :
    op (op (4*x+3) y) z = 2 ^ (2 ^ (4*x+3) * (2*y+1)) * (2*z+1) := rfl

/-! ## 3. Combinatory completeness -/

/-- Expressions in the operation, with variables and arbitrary constants. -/
inductive Tm
  | c (n : Nat)
  | v (i : Nat)
  | app (f a : Tm)

def Tm.eval (e : Nat → Nat) : Tm → Nat
  | .c n => n
  | .v i => e i
  | .app f a => op (f.eval e) (a.eval e)

def set (e : Nat → Nat) (i a : Nat) : Nat → Nat := fun j => if j = i then a else e j

/-- 24 is the identity program. -/
theorem red_id (z : Nat) : Red (op 24 z) z := by
  have : op 24 z = op (op (4*0+3) 1) z := rfl
  rw [this]
  exact .trans (.s 0 1 z) (.k z _)

def lam (i : Nat) : Tm → Tm
  | .c n => .app (.c 1) (.c n)
  | .v j => if j = i then .c 24 else .app (.c 1) (.v j)
  | .app f a => .app (.app (.c 0) (.app (.c 0) (lam i a))) (lam i f)

theorem lam_free (i : Nat) (e : Nat → Nat) (a : Nat) (t : Tm) :
    (lam i t).eval (set e i a) = (lam i t).eval e := by
  induction t with
  | c n => rfl
  | v j =>
    simp only [lam]
    split
    · rfl
    · rename_i h; simp [Tm.eval, set, h]
  | app f b hf hb => simp only [lam, Tm.eval, hf, hb]

/-- Any expression in the variable `i` is computed by one number. -/
theorem complete (i : Nat) (e : Nat → Nat) (a : Nat) (t : Tm) :
    Red (op ((lam i t).eval e) a) (t.eval (set e i a)) := by
  induction t with
  | c n => exact .k n a
  | v j =>
    simp only [lam]
    split
    · rename_i h; simp only [Tm.eval, set, h, ite_true]; exact red_id a
    · rename_i h; simp only [Tm.eval, set, h, ite_false]; exact .k (e j) a
  | app f b hf hb =>
    simp only [lam, Tm.eval, stem_eq]
    exact .trans (.s _ _ _) (.app hf hb)

/-- Every program has a fixed point, which gives unbounded recursion. -/
theorem fixed_point (f : Nat) : ∃ x, Red x (op f x) := by
  let t : Tm := .app (.c f) (.app (.v 0) (.v 0))
  let w := (lam 0 t).eval (fun _ => 0)
  exact ⟨op w w, by simpa [t, Tm.eval, set] using complete 0 (fun _ => 0) w t⟩

/-- Classical S as a number, from the same construction. -/
def sTm : Tm := lam 0 (lam 1 (lam 2 (.app (.app (.v 0) (.v 2)) (.app (.v 1) (.v 2)))))

/-! ## 4. The result does not depend on the order of the rules -/

inductive Par : Tree → Tree → Prop
  | leaf : Par leaf leaf
  | app {f g x y} : Par f g → Par x y → Par (app f x) (app g y)
  | k {y y'} (z) : Par y y' → Par (app (app (app leaf leaf) y) z) y'
  | s {x x' y y' z z'} : Par x x' → Par y y' → Par z z' →
      Par (app (app (app leaf (app leaf x)) y) z) (app (app y' z') (app x' z'))

theorem Par.rfl' : ∀ t, Par t t
  | .leaf => .leaf
  | .app f x => .app (Par.rfl' f) (Par.rfl' x)

def dev : Tree → Tree
  | leaf => leaf
  | app (app (app leaf leaf) y) _ => dev y
  | app (app (app leaf (app leaf x)) y) z => app (app (dev y) (dev z)) (app (dev x) (dev z))
  | app f x => app (dev f) (dev x)

theorem par_leaf {t} (h : Par leaf t) : t = leaf := by cases h; rfl

theorem par_k {y t} (h : Par (app (app leaf leaf) y) t) :
    ∃ y', t = app (app leaf leaf) y' ∧ Par y y' := by
  cases h with
  | app h1 h2 =>
    cases h1 with
    | app a b => cases a; cases b; exact ⟨_, rfl, h2⟩

theorem par_s {x y t} (h : Par (app (app leaf (app leaf x)) y) t) :
    ∃ x' y', t = app (app leaf (app leaf x')) y' ∧ Par x x' ∧ Par y y' := by
  cases h with
  | app h1 h2 =>
    cases h1 with
    | app a b =>
      cases a
      cases b with
      | app c d => cases c; exact ⟨_, _, rfl, d, h2⟩

theorem triangle {t u} (h : Par t u) : Par u (dev t) := by
  induction h with
  | leaf => exact .leaf
  | k z _ ih => simpa only [dev] using ih
  | s _ _ _ ix iy iz => simpa only [dev] using Par.app (.app iy iz) (.app ix iz)
  | @app f g x y hf hx ihf ihx =>
    unfold dev
    split
    · rename_i heq; cases heq
    · rename_i y0 z0 heq
      cases heq
      obtain ⟨y', rfl, _⟩ := par_k hf
      have : Par (app (app leaf leaf) y') (app (app leaf leaf) (dev y0)) := by simpa [dev] using ihf
      cases this with
      | app _ q => exact .k _ q
    · rename_i x0 y0 z0 heq
      cases heq
      obtain ⟨x', y', rfl, _, _⟩ := par_s hf
      have : Par (app (app leaf (app leaf x')) y') (app (app leaf (app leaf (dev x0))) (dev y0)) := by
        simpa [dev] using ihf
      cases this with
      | app p q =>
        cases p with
        | app _ p => cases p with
          | app _ p => exact .s p q ihx
    · rename_i heq
      cases heq
      exact .app ihf ihx

inductive Star : Tree → Tree → Prop
  | refl (a) : Star a a
  | tail {a b c} : Star a b → Par b c → Star a c

theorem Star.trans {a b c} (h : Star a b) (g : Star b c) : Star a c := by
  induction g with
  | refl => exact h
  | tail _ p ih => exact .tail ih p

theorem strip {a b c} (h : Star a b) (p : Par a c) : ∃ d, Par b d ∧ Star c d := by
  induction h with
  | refl => exact ⟨c, p, .refl _⟩
  | tail _ q ih =>
    obtain ⟨d, h1, h2⟩ := ih
    exact ⟨_, triangle q, .tail h2 (triangle h1)⟩

theorem confluent {a b c} (h : Star a b) (g : Star a c) : ∃ d, Star b d ∧ Star c d := by
  induction g with
  | refl => exact ⟨b, .refl _, h⟩
  | tail _ q ih =>
    obtain ⟨d, h1, h2⟩ := ih
    obtain ⟨e, h3, h4⟩ := strip h2 q
    exact ⟨e, .tail h1 h3, h4⟩

theorem Star.app {f g x y} (h : Star f g) (k : Star x y) : Star (app f x) (app g y) := by
  have one : Star (Tree.app f x) (Tree.app g x) := by
    induction h with
    | refl => exact .refl _
    | tail _ p ih => exact .tail ih (.app p (Par.rfl' _))
  refine one.trans ?_
  induction k with
  | refl => exact .refl _
  | tail _ p ih => exact .tail ih (.app (Par.rfl' _) p)

theorem lift {a b} (h : Red a b) : ∀ s t, code s = a → code t = b → Star s t := by
  induction h with
  | refl => intro s t h1 h2; rw [code_inj (h1.trans h2.symm)]; exact .refl _
  | @trans a b c _ _ i j =>
    intro s t h1 h2
    obtain ⟨m, hm⟩ := code_surj b
    exact (i s m h1 hm).trans (j m t hm h2)
  | k y z =>
    intro s t h1 h2
    obtain ⟨z', rfl⟩ := code_surj z
    subst h2
    have : s = app (app (app leaf leaf) t) z' := code_inj h1
    subst this
    exact .tail (.refl _) (.k _ (Par.rfl' _))
  | s x y z =>
    intro s t h1 h2
    obtain ⟨x', rfl⟩ := code_surj x
    obtain ⟨y', rfl⟩ := code_surj y
    obtain ⟨z', rfl⟩ := code_surj z
    have e1 : s = app (app (app leaf (app leaf x')) y') z' :=
      code_inj (by rw [h1, ← stem_eq]; rfl)
    have e2 : t = app (app y' z') (app x' z') := code_inj h2
    subst e1 e2
    exact .tail (.refl _) (.s (Par.rfl' _) (Par.rfl' _) (Par.rfl' _))
  | @app f g x y _ _ i j =>
    intro s t h1 h2
    obtain ⟨f', rfl⟩ := code_surj f
    obtain ⟨g', rfl⟩ := code_surj g
    obtain ⟨x', rfl⟩ := code_surj x
    obtain ⟨y', rfl⟩ := code_surj y
    have e1 : s = app f' x' := code_inj h1
    have e2 : t = app g' y' := code_inj h2
    subst e1 e2
    exact (i _ _ rfl rfl).app (j _ _ rfl rfl)

theorem par_red {s t} (h : Par s t) : Red (code s) (code t) := by
  induction h with
  | leaf => exact .refl _
  | app _ _ i j => exact .app i j
  | k z _ i => exact .trans (.k _ _) i
  | @s x x' y y' z z' _ _ _ i j k =>
    have : code (app (app (app leaf (app leaf x)) y) z) = op (op (4 * code x + 3) (code y)) (code z) := by
      rw [← stem_eq]; rfl
    rw [this]
    exact .trans (.s _ _ _) (.app (.app j k) (.app i k))

theorem star_red {s t} (h : Star s t) : Red (code s) (code t) := by
  induction h with
  | refl => exact .refl _
  | tail _ p ih => exact .trans ih (par_red p)

/-- Church-Rosser on the natural numbers. -/
theorem church_rosser {a b c : Nat} (h : Red a b) (g : Red a c) : ∃ d, Red b d ∧ Red c d := by
  obtain ⟨a', rfl⟩ := code_surj a
  obtain ⟨b', rfl⟩ := code_surj b
  obtain ⟨c', rfl⟩ := code_surj c
  obtain ⟨d, h1, h2⟩ := confluent (lift h _ _ rfl rfl) (lift g _ _ rfl rfl)
  exact ⟨code d, star_red h1, star_red h2⟩

theorem normal_zero {t} (h : Star leaf t) : t = leaf := by
  induction h with
  | refl => rfl
  | tail _ p ih => subst ih; exact par_leaf p

theorem normal_one {t} (h : Star (app leaf leaf) t) : t = app leaf leaf := by
  induction h with
  | refl => rfl
  | tail _ p ih => subst ih; cases p with | app a b => cases a; cases b; rfl

/-- The calculus does not collapse: no program returns both 0 and 1. -/
theorem consistent (a : Nat) : ¬ (Red a 0 ∧ Red a 1) := by
  rintro ⟨h, g⟩
  obtain ⟨d, h1, h2⟩ := church_rosser h g
  obtain ⟨d', rfl⟩ := code_surj d
  have e1 := normal_zero (lift h1 leaf d' rfl rfl)
  have e2 := normal_one (lift h2 (app leaf leaf) d' rfl rfl)
  rw [e1] at e2; cases e2

#print axioms complete
#print axioms fixed_point
#print axioms church_rosser
#print axioms consistent
/-! ## 5. Turing completeness: every two-counter program is one number -/

def e0 : Nat → Nat := fun _ => 0

theorem fn3 (t : Tm) : ∃ F, ∀ a b c,
    Red (op (op (op F a) b) c) (t.eval (set (set (set e0 0 a) 1 b) 2 c)) := by
  refine ⟨(lam 0 (lam 1 (lam 2 t))).eval e0, fun a b c => ?_⟩
  refine .trans (.app (.app (complete 0 e0 a _) (.refl _)) (.refl _)) ?_
  refine .trans (.app (complete 1 _ b _) (.refl _)) ?_
  exact complete 2 _ c t

theorem fn4 (t : Tm) : ∃ F, ∀ a b c d,
    Red (op (op (op (op F a) b) c) d) (t.eval (set (set (set (set e0 0 a) 1 b) 2 c) 3 d)) := by
  refine ⟨(lam 0 (lam 1 (lam 2 (lam 3 t)))).eval e0, fun a b c d => ?_⟩
  refine .trans (.app (.app (.app (complete 0 e0 a _) (.refl _)) (.refl _)) (.refl _)) ?_
  refine .trans (.app (.app (complete 1 _ b _) (.refl _)) (.refl _)) ?_
  refine .trans (.app (complete 2 _ c _) (.refl _)) ?_
  exact complete 3 _ d t

/-- A successor for counters that can be taken apart again. -/
theorem succ_exists : ∃ S, ∀ n z s, Red (op (op (op S n) z) s) (op s n) := by
  obtain ⟨F, h⟩ := fn3 (.app (.v 2) (.v 0))
  exact ⟨F, fun n z s => by simpa [Tm.eval, set] using h n z s⟩

noncomputable def suc : Nat := Classical.choose succ_exists
theorem suc_red (n z s : Nat) : Red (op (op (op suc n) z) s) (op s n) :=
  Classical.choose_spec succ_exists n z s

noncomputable def num : Nat → Nat
  | 0 => 1
  | n+1 => op suc (num n)

/-- Jumps go to a line number. A line past the end halts. -/
inductive Instr
  | incA (next : Nat)
  | incB (next : Nat)
  | decA (pos zer : Nat)
  | decB (pos zer : Nat)

def exec : Instr → Nat → Nat → Nat × Nat × Nat
  | .incA n, a, b => (n, a+1, b)
  | .incB n, a, b => (n, a, b+1)
  | .decA _ z, 0, b => (z, 0, b)
  | .decA p _, a+1, b => (p, a, b)
  | .decB _ z, a, 0 => (z, a, 0)
  | .decB p _, a, b+1 => (p, a, b)

noncomputable def call (g : Nat) (c : Nat × Nat × Nat) : Nat :=
  op (op (op g (num c.1)) (num c.2.1)) (num c.2.2)

theorem instr_exists (i : Instr) : ∃ B, ∀ g a b,
    Red (op (op (op B g) (num a)) (num b)) (call g (exec i a b)) := by
  cases i with
  | incA n =>
    obtain ⟨F, h⟩ := fn3 (.app (.app (.app (.v 0) (.c (num n))) (.app (.c suc) (.v 1))) (.v 2))
    exact ⟨F, fun g a b => by simpa [Tm.eval, set, call, exec, num] using h g (num a) (num b)⟩
  | incB n =>
    obtain ⟨F, h⟩ := fn3 (.app (.app (.app (.v 0) (.c (num n))) (.v 1)) (.app (.c suc) (.v 2)))
    exact ⟨F, fun g a b => by simpa [Tm.eval, set, call, exec, num] using h g (num a) (num b)⟩
  | decA p z =>
    obtain ⟨H, hH⟩ := fn3 (.app (.app (.app (.v 0) (.c (num p))) (.v 2)) (.v 1))
    obtain ⟨F, h⟩ := fn3 (.app (.app (.v 1) (.app (.app (.app (.v 0) (.c (num z))) (.v 1)) (.v 2)))
      (.app (.app (.c H) (.v 0)) (.v 2)))
    refine ⟨F, fun g a b => ?_⟩
    have h1 := h g (num a) (num b)
    simp [Tm.eval, set] at h1
    refine .trans h1 ?_
    cases a with
    | zero => exact .k _ _
    | succ a =>
      refine .trans (suc_red _ _ _) ?_
      simpa [Tm.eval, set, call, exec] using hH g (num b) (num a)
  | decB p z =>
    obtain ⟨H, hH⟩ := fn3 (.app (.app (.app (.v 0) (.c (num p))) (.v 1)) (.v 2))
    obtain ⟨F, h⟩ := fn3 (.app (.app (.v 2) (.app (.app (.app (.v 0) (.c (num z))) (.v 1)) (.v 2)))
      (.app (.app (.c H) (.v 0)) (.v 1)))
    refine ⟨F, fun g a b => ?_⟩
    have h1 := h g (num a) (num b)
    simp [Tm.eval, set] at h1
    refine .trans h1 ?_
    cases b with
    | zero => exact .k _ _
    | succ b =>
      refine .trans (suc_red _ _ _) ?_
      simpa [Tm.eval, set, call, exec] using hH g (num a) (num b)

/-- The answer `(a, b)` is the pair `(0⋆a)⋆b`, which is not a redex. -/
noncomputable def answer (a b : Nat) : Nat := op (op 0 (num a)) (num b)

noncomputable def after (P : List Instr) (g l a b : Nat) : Nat :=
  match P[l]? with
  | none => answer a b
  | some i => call g (exec i a b)

theorem dispatch (P : List Instr) : ∃ D, ∀ g l a b,
    Red (op (op (op (op D g) (num l)) (num a)) (num b)) (after P g l a b) := by
  induction P with
  | nil =>
    obtain ⟨F, h⟩ := fn4 (.app (.app (.c 0) (.v 2)) (.v 3))
    exact ⟨F, fun g l a b => by simpa [Tm.eval, set, after, answer] using h g (num l) (num a) (num b)⟩
  | cons i P ih =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨B, hB⟩ := instr_exists i
    obtain ⟨H, hH⟩ := fn4 (.app (.app (.app (.app (.c D) (.v 0)) (.v 3)) (.v 1)) (.v 2))
    obtain ⟨F, h⟩ := fn4 (.app (.app (.v 1) (.app (.app (.app (.c B) (.v 0)) (.v 2)) (.v 3)))
      (.app (.app (.app (.c H) (.v 0)) (.v 2)) (.v 3)))
    refine ⟨F, fun g l a b => ?_⟩
    have h1 := h g (num l) (num a) (num b)
    simp [Tm.eval, set] at h1
    refine .trans h1 ?_
    cases l with
    | zero =>
      refine .trans (.k _ _) ?_
      simpa [after] using hB g a b
    | succ l =>
      refine .trans (suc_red _ _ _) ?_
      have h2 := hH g (num a) (num b) (num l)
      simp [Tm.eval, set] at h2
      refine .trans h2 ?_
      simpa [after] using hD g l a b

def runs (P : List Instr) : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, c => c
  | k+1, c =>
    match P[c.1]? with
    | none => c
    | some i => runs P k (exec i c.2.1 c.2.2)

/-- One number `G` runs the whole program and returns its halting counters. -/
theorem turing (P : List Instr) : ∃ G, ∀ k c,
    P[(runs P k c).1]? = none →
    Red (call G c) (answer (runs P k c).2.1 (runs P k c).2.2) := by
  obtain ⟨D, hD⟩ := dispatch P
  obtain ⟨G, hG⟩ := fixed_point D
  have one : ∀ c, Red (call G c) (after P G c.1 c.2.1 c.2.2) := fun c =>
    .trans (.app (.app (.app hG (.refl _)) (.refl _)) (.refl _)) (hD G c.1 c.2.1 c.2.2)
  refine ⟨G, fun k => ?_⟩
  induction k with
  | zero =>
    intro c h
    have := one c
    simp only [runs] at h ⊢
    simpa [after, h] using this
  | succ k ih =>
    intro c h
    cases e : P[c.1]? with
    | none =>
      have := one c
      simpa [after, e, runs] using this
    | some i =>
      have h1 := one c
      simp only [after, e] at h1
      simp only [runs, e] at h ⊢
      exact .trans h1 (ih _ h)

/-! ## 6. Periodic functions: one symbolic reduction proves the period -/

theorem fn2 (t : Tm) : ∃ F, ∀ a b, Red (op (op F a) b) (t.eval (set (set e0 0 a) 1 b)) := by
  refine ⟨(lam 0 (lam 1 t)).eval e0, fun a b => ?_⟩
  exact .trans (.app (complete 0 e0 a _) (.refl _)) (complete 1 _ b t)

/-- `v + k` for an arbitrary number `v`, which need not be a numeral. -/
noncomputable def plus (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => op suc (plus v k)

theorem chain (vals : List Nat) : ∃ C, ∀ g,
    (∀ v, Red (op (op C g) (plus v vals.length)) (op g v)) ∧
    (∀ n (h : n < vals.length), Red (op (op C g) (num n)) vals[n]) := by
  induction vals with
  | nil => exact ⟨24, fun g => ⟨fun v => .app (red_id g) (.refl _), fun n h => absurd h (by simp)⟩⟩
  | cons c vals ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨F, h⟩ := fn2 (.app (.app (.v 1) (.c c)) (.app (.c C) (.v 0)))
    have h' : ∀ g n, Red (op (op F g) n) (op (op n c) (op C g)) :=
      fun g n => by simpa [Tm.eval, set] using h g n
    refine ⟨F, fun g => ⟨fun v => ?_, fun n hn => ?_⟩⟩
    · exact .trans (h' g _) (.trans (suc_red _ _ _) ((hC g).1 v))
    · cases n with
      | zero => exact .trans (h' g _) (.k _ _)
      | succ n =>
        exact .trans (h' g _) (.trans (suc_red _ _ _) ((hC g).2 n (by simpa using hn)))

theorem num_plus (n k : Nat) : plus (num n) k = num (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [plus, ih]; rfl

/-- `period` is a statement about every argument `v`; with one value per residue
it determines the program on all numerals. -/
theorem periodic (vals : List Nat) (pos : 0 < vals.length) : ∃ F,
    (∀ v, Red (op F (plus v vals.length)) (op F v)) ∧
    (∀ n, Red (op F (num n)) (vals[n % vals.length]'(Nat.mod_lt _ pos))) := by
  obtain ⟨C, hC⟩ := chain vals
  obtain ⟨F, hF⟩ := fixed_point C
  have period : ∀ v, Red (op F (plus v vals.length)) (op F v) :=
    fun v => .trans (.app hF (.refl _)) ((hC F).1 v)
  refine ⟨F, period, fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_or_ge n vals.length with h | h
    · have := (hC F).2 n h
      simp only [Nat.mod_eq_of_lt h]
      exact .trans (.app hF (.refl _)) this
    · have h1 := period (num (n - vals.length))
      rw [num_plus, Nat.sub_add_cancel h] at h1
      have h2 := ih (n - vals.length) (by omega)
      have e : (n - vals.length) % vals.length = n % vals.length := (Nat.mod_eq_sub_mod h).symm
      simp only [e] at h2
      exact .trans h1 h2

#print axioms turing
#print axioms periodic
end Unit2
