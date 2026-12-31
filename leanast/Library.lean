import Std
import leanast.Extract

/- Scan theorem statements and definition bodies separately. We compare
   extracted arithmetic functions; no theorem is identified with its proof. -/
open Lean Extract

namespace LibraryScan

def sub (n m : Nat) := n - m

def shl (n m : Nat) := n <<< m

def scope? (m : Name) : Option String :=
  if (`Init).isPrefixOf m then some "Init"
  else if (`Std).isPrefixOf m then some "Std"
  else if (`Lean).isPrefixOf m then some "Lean"
  else none

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let .defnInfo d ← getConstInfo ``shl | throwError "missing shl"
  let .lam _ _ (.lam _ _ (.app (.app head _) _) _) _ := d.value | throwError "shl"
  let .defnInfo subDef ← getConstInfo ``sub | throwError "missing sub"
  let .lam _ _ (.lam _ _ (.app (.app subHead _) _) _) _ := subDef.value | throwError "sub"
  let ops := (subHead, "-") :: (head, "<<") :: heads env
  let mut totals : Std.HashMap String Nat := {}
  for (name, decl) in env.constants.toList do
    if name.isInternal || name.hasMacroScopes then continue
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    let some lib := scope? mod | continue
    let some (kind, e) := (match decl with
      | .thmInfo i => some ("theorem", i.type)
      | .defnInfo i => some ("def", i.value)
      | _ => none) | continue
    let k := lib ++ "." ++ kind
    totals := totals.insert k (totals.getD k 0 + 1)
    let terms := visit ops e
    unless terms.isEmpty do
      IO.println ("EXPR " ++ (toJson #[lib, kind, mod.toString, name.toString] |>.compress)
        ++ " " ++ (toJson (terms.map Prod.fst)).compress)
  IO.println ("SCANNED " ++ (toJson totals.toList).compress)
end LibraryScan
