import BtcLean.Impl.ISA.X86.ExecuteWireDeferClear

/-!
  # The linked x86-64 release call

  Checked claims:
  * The closure pointer and method reach the indirect R11 call with the +348 link.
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

/-- The measured closure supplies R11 and the indirect call saves
+348 just below the outer frame. -/
theorem wireDeferCall
    (mapped : Mapped btcdAMD64TxEncodeBase btcdAMD64TxEncode m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size)
    (read : UserSpan p.readable sp 152)
    (write : UserSpan p.writable (sp - 8) 8)
    (top : r 4 = sp) (closure : readLE m (sp + 144) 8 = sp + 80)
    (method : readLE m (sp + 80) 8 = btcdAMD64TxEncodeDeferBase) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBase + 334, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeDeferBase ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 2 = sp + 80 ∧ t.regs 11 = btcdAMD64TxEncodeDeferBase ∧
      t.mem = storeLE 8 m (sp - 8) (btcdAMD64TxEncodeBase + 348)) := by
  x86_block mapped
  simp only [zeroAdd, top, closure, addZero, method]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), write,
    by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
