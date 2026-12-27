import BtcLean.Impl.ISA.RV64.WideTactic

/-!
  # Parts of a long function

  The kernel reads an instruction by a walk from the first byte of the function. That
  is slow behind the first thousand bytes. The command `code_window` names a short part
  of the code, and the proofs about this part read the instructions from there.

  Checked claims:

  * `Loaded.part`: a part of a loaded function is loaded.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Wide
open Lean Meta Elab Command Term

/-- A part of a loaded function is loaded. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Wide.Loaded.part {p : Permissions} {i : CodeImage}
    {m : Memory} (h : Loaded p i m) {base : Word} {bytes : Array (BitVec 8)} {off : Nat}
    (same : (i.bytes.toList.drop off).take bytes.size = bytes.toList) (some : bytes.size ≠ 0)
    (at_ : base = i.base + BitVec.ofNat 64 off) (even : off % 2 = 0)
    (_ : i.bytes.size < 2 ^ 63) : Loaded p ⟨base, bytes⟩ m := by
  obtain ⟨code, low, run⟩ := h
  have fit : off + bytes.size ≤ i.bytes.size := by
    have := congrArg List.length same
    simp only [List.length_take, List.length_drop, Array.length_toList] at this
    omega
  subst at_
  have go (j : Nat) : i.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
      i.base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨fun j lt => ?_, ?_, ?_⟩
  · dsimp only at lt ⊢
    rw [go, code (off + j) (by omega), getElem!_pos i.bytes (off + j) (by omega),
      getElem!_pos bytes j lt]
    have := congrArg (fun l : List (BitVec 8) => (l[j]? : Option (BitVec 8))) same
    simp only [List.getElem?_take, List.getElem?_drop, Array.getElem?_toList] at this
    rw [ite_eq_left lt, Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem lt] at this
    exact Option.some.inj this
  · dsimp only at low ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · exact run.field off bytes.size fit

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
      h.part (off := $off) (by rfl) (by decide) (by rfl) (by decide) (by decide)))

end BtcLean.Impl.ISA.RV64.Decode
