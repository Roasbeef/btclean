import BtcLean.Impl.ISA.X86.ExecuteWireVariable

/-!
  # The x86-64 script length call

  Checked claims:
  * The script length becomes the count and the same scratch slice reaches the writer.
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

/-- The measured count call passes the current script length and
reorders the scratch arguments without changing the caller frame. -/
theorem variableLength
    (mapped : Mapped btcdAMD64WriteVarBytesBufBase btcdAMD64WriteVarBytesBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteVarBytesBufBase btcdAMD64WriteVarBytesBuf.size)
    (push : UserSpan p.writable (r 4 - 8) 8) :
    CheckedArrives p ⟨btcdAMD64WriteVarBytesBufBase + 44, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64WriteVarIntBufBase ∧ t.regs 4 = r 4 - 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 7 = r 6 ∧
      t.regs 6 = r 9 ∧ t.regs 8 = r 10 ∧ t.regs 9 = r 11 ∧
      t.mem = storeLE 8 m (r 4 - 8) (btcdAMD64WriteVarBytesBufBase + 61)) := by
  x86_block mapped
  exact ⟨push, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
