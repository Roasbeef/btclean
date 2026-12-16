import BtcLean.Impl.ISA.X86.ExecuteWireOutputReturn

/-!
  # The x86-64 base transaction lock time

  Checked claims:
  * The reached marker selects the lock-time store through the original scratch pointer.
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

/-- A zero witness marker bypasses the witness loop. The low four
bytes of the measured header field are stored at the saved address. -/
theorem wireLockBytes {dst : Word} {value : UInt32}
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size)
    (read : UserSpan p.readable sp 184)
    (header : UserSpan p.readable (r 2 + 56) 4) (write : UserSpan p.writable dst 4)
    (top : r 4 = sp) (flag : readLE m (sp + 79) 1 = 0)
    (buffer : readLE m (sp + 160) 8 = dst)
    (field : (readLE m (r 2 + 56) 4).truncate 32 = value.toBitVec) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase + 690, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBodyBase + 736 ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 3 = dst ∧
      t.mem = storeLE 4 m dst (value.toBitVec.zeroExtend 64)) := by
  x86_block mapped
  simp only [top, zeroAdd, flag]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  simp only [top, zeroAdd, field, buffer, addZero]
  exact ⟨header, Spend.xSlot read (by decide), write, by dsimp only; decide,
    _, .refl, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
