import BtcLean.Impl.ISA.X86.ExecuteWirePoint

/-!
  # The x86-64 input to outpoint call

  Checked claims:
  * The row passes its byte read before the direct call and the arguments survive.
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

/-- The input nil check reads its first byte and the outpoint writer
receives the same row, both versions and the same buffer. -/
theorem wireOutpoint
    (mapped : Mapped btcdAMD64WriteTxInBufBase btcdAMD64WriteTxInBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteTxInBufBase btcdAMD64WriteTxInBuf.size)
    (read : UserSpan p.readable (r 6) 1) (push : UserSpan p.writable (r 4 - 8) 8) :
    CheckedArrives p ⟨btcdAMD64WriteTxInBufBase + 58, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64WriteOutPointBufBase ∧ t.regs = put r 4 (r 4 - 8) ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (r 4 - 8) (btcdAMD64WriteTxInBufBase + 69)) := by
  x86_block mapped
  simp only [zeroAdd, addZero]
  exact ⟨read, push, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
