import Lean
import aststudy.Patterns

/-! Match expressions after elaboration, including the concrete Nat instances.
    Traverse theorem statements only. Bound variables use de Bruijn indices. -/
open Lean
namespace Extract

def plus (n m : Nat) := n + m
def times (n m : Nat) := n * m
def pow (n m : Nat) := n ^ m
def div (n m : Nat) := n / m
def rem (n m : Nat) := n % m
def shr (n m : Nat) := n >>> m
def mask (n m : Nat) := n &&& m

def templates : List (Name × String) :=
  [(``plus, "+"), (``times, "*"), (``pow, "**"), (``div, "//"),
   (``rem, "%"), (``shr, ">>"), (``mask, "&")]

def heads (env : Environment) : List (Expr × String) := templates.filterMap fun (name, sym) => do
  let .defnInfo info ← env.find? name | none
  let .lam _ _ (.lam _ _ (.app (.app head _) _) _) _ := info.value | none
  return (head, sym)

structure Form where
  text : String
  idx : Option Nat

def merge (a b : Form) (sym : String) : Option Form := do
  guard (a.idx.isNone || b.idx.isNone || a.idx == b.idx)
  return ⟨"(" ++ a.text ++ sym ++ b.text ++ ")", a.idx.orElse (fun _ => b.idx)⟩

partial def decode (ops : List (Expr × String)) (e : Expr) : Option Form := do
  let t := e.consumeMData
  if let .bvar i := t then return ⟨"n", some i⟩
  if let some n := t.rawNatLit? then return ⟨toString n, none⟩
  if t.isAppOfArity ``OfNat.ofNat 3 then
    let some n := t.getAppArgs[1]!.rawNatLit? | none
    guard (t == mkNatLit n)
    return ⟨toString n, none⟩
  if t.isAppOfArity ``Nat.succ 1 then
    merge (← decode ops t.appArg!) ⟨"1", none⟩ "+"
  else
    let .app (.app head a) b := t | none
    let some (_, sym) := ops.find? (fun p => p.1 == head) | none
    merge (← decode ops a) (← decode ops b) sym

partial def visit (ops : List (Expr × String)) (e : Expr) : Array (String × Expr) := Id.run do
  match e with
  | .app f x =>
    let mut out := #[]
    if let some form := decode ops e then
      if form.idx.isSome then out := out.push (form.text, e)
    return out ++ visit ops f ++ visit ops x
  | .forallE _ t b _ | .lam _ t b _ => return visit ops t ++ visit ops b
  | .letE _ t v b _ => return visit ops t ++ visit ops v ++ visit ops b
  | .mdata _ t | .proj _ _ t => return visit ops t
  | _ => return #[]

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let ops := heads env
  unless ops.length == templates.length do throwError "unexpected operator shape"
  let mut examples : Std.HashMap String Expr := {}
  let mut totals : Std.HashMap String Nat := {}
  for (name, decl) in env.constants.toList do
    let .thmInfo info := decl | continue
    if name.isInternal || name.hasMacroScopes then continue
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    let sectionName :=
      if name == ``Patterns.all_shared then "ported"
      else if mod == `unit.Unit then "unit"
      else if (`Init).isPrefixOf mod && (`Nat).isPrefixOf name then "init"
      else ""
    if sectionName.isEmpty then continue
    totals := totals.insert sectionName (totals.getD sectionName 0 + 1)
    let terms := visit ops info.type
    unless terms.isEmpty do
      IO.println ("AST " ++ (toJson (sectionName, toString name, terms.map Prod.fst)).compress)
      for (s, e) in terms do
        if !examples.contains s then examples := examples.insert s e
  for (s, e) in examples.toList do
    let mut values : Array Nat := #[]
    for i in [:65] do
      let arg := e.replace fun t => if t.isBVar then some (mkNatLit i) else none
      let val ← Meta.withTransparency .all (Meta.whnf arg)
      let some n ← (Meta.evalNat val).run | throwError "cannot reduce {arg}: {val}"
      values := values.push n
    IO.println ("VALUES " ++ (toJson (s, values)).compress)
  IO.println ("TOTAL " ++ (toJson totals.toList).compress)

end Extract
