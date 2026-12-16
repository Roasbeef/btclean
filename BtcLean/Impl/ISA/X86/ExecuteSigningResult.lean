import BtcLean.Impl.ISA.X86.ExecuteSingleCall

/-!
  # The ordinary digest allocation

  Checked claims:
  * The checked caller reaches the allocator with the linked
    array descriptor and the ordinary return word on the stack.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The actual CALL uses the 32-byte array descriptor and saves the
return address at the base of the frame. -/
theorem signingResult
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (write : UserSpan p.writable sp 8) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 593, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewObjectBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = btcdAMD64SingleTypeBase ∧
      t.mem = storeLE 8 m sp (btcdAMD64CalcSignatureHashBase + 605)) := by
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨write, by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
