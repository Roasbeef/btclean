import BtcLean.Impl.ISA.X86.ExecuteWireAmountSave

/-!
  # The x86-64 output amount store

  Checked claims:
  * The measured row supplies the entire eight-byte scratch vector.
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

/-- The linked output writer reads one 64-bit amount and immediately
stores that same word to the beginning of the actual scratch slice. -/
theorem wireAmountFill
    (mapped : Mapped btcdAMD64WriteTxOutBufBase btcdAMD64WriteTxOutBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteTxOutBufBase btcdAMD64WriteTxOutBuf.size)
    (read : UserSpan p.readable (r 6) 8) (write : UserSpan p.writable (r 8) 8) :
    CheckedArrives p ⟨btcdAMD64WriteTxOutBufBase + 85, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64WriteTxOutBufBase + 91 ∧ t.regs = put r 2 (readLE m (r 6) 8) ∧
      t.fsBase = fs ∧ t.mem = storeLE 8 m (r 8) (readLE m (r 6) 8)) := by
  x86_block mapped
  simp only [zeroAdd, addZero]
  exact ⟨read, write, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
