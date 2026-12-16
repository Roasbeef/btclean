import BtcLean.Impl.ISA.X86.ExecuteSerializerArm

/-!
  # The call to the transaction writer

  Checked claims:
  * All five arguments come from the saved fields. The buffer
    argument uses the actual address and the checked size.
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

/-- The linked call passes the reloaded body and writer, both real
mode fields and the local scratch slice. The pushed link is +319. -/
theorem serializerBody
    (mapped : Mapped btcdAMD64TxEncodeBase btcdAMD64TxEncode m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size)
    (read : UserSpan p.readable sp 200)
    (push : UserSpan p.writable (sp - 8) 8) (top : r 4 = sp) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBase + 264, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBodyBase ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = readLE m (sp + 168) 8 ∧ t.regs 3 = readLE m (sp + 176) 8 ∧
      t.regs 1 = readLE m (sp + 184) 8 ∧
      t.regs 7 = ((readLE m (sp + 192) 4).truncate 32).zeroExtend 64 ∧
      t.regs 6 = ((readLE m (sp + 196) 4).truncate 32).zeroExtend 64 ∧
      t.regs 8 = r 2 ∧ t.regs 9 = 8 ∧ t.regs 10 = r 11 ∧
      t.mem = storeLE 8 m (sp - 8) (btcdAMD64TxEncodeBase + 319)) := by
  x86_block mapped
  simp only [top, zeroAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    push, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
