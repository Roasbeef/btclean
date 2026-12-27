import BtcLean.Impl.ISA.RV64.Chain.CodePart
import BtcLean.Impl.ISA.RV64.WideTactic

/-!
  # Parts of a long function

  The kernel reads an instruction by a walk from the first byte of the function. That
  is slow behind the first thousand bytes. The command `code_window` names a short part
  of the code, and the proofs about this part read the instructions from there.
  It also proves, with `Loaded.part`, that the part is loaded if the function is.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Wide
open Lean Meta Elab Command Term

/-- Name the bytes of a function from an offset on, and prove that this part is
loaded if the function is. -/
elab (name := codeWindow) doc:docComment "code_window " name:ident " := " image:term:max off:num
    size:num : command => do
  let (base, code) ← liftTermElabM do
    let i ← elabTermAndSynthesize image (some (mkConst ``CodeImage))
    let_expr CodeImage.mk base bytes := ← whnfD i | throwError "unknown image"
    let start ← unsafe evalExpr (BitVec 64) (← inferType base) base
    let code ← unsafe evalExpr (Array (BitVec 8)) (← inferType bytes) bytes
    return (start.toNat, code)
  let bytes := code.extract off.getNat (off.getNat + size.getNat)
  let cells ← bytes.mapM fun b => `(term| BitVec.ofNat 8 $(Syntax.mkNumLit (toString b.toNat)))
  elabCommand (← `(command| $doc:docComment def $name : Array (BitVec 8) := #[$cells,*]))
  let start := Syntax.mkNumLit (toString (base + off.getNat))
  let rule := mkIdentFrom name (name.getId ++ `loaded)
  let p := mkIdent `p
  let m := mkIdent `m
  elabCommand (← `(command|
    /-- This part of the code is loaded if the function is. -/
    theorem $rule {$p : Permissions} {$m : Memory} (h : Loaded $p $image $m) :
        Loaded $p ⟨BitVec.ofNat 64 $start, $name⟩ $m :=
      h.part $off (by rfl) (by rfl) (by rfl) (by rfl)))

end BtcLean.Impl.ISA.RV64.Decode
