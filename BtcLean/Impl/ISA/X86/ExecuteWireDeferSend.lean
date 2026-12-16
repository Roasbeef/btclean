import BtcLean.Impl.ISA.X86.ExecuteWireDeferStart

/-!
  # The x86-64 nonblocking send call

  Checked claims:
  * The final two slice words precede the checked call with its actual source element.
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

/-- Both bounds are stored and BX names the complete submitted
slice header. The linked call pushes the +55 return. -/
theorem wireDeferSend
    (mapped : Mapped btcdAMD64TxEncodeDeferBase btcdAMD64TxEncodeDefer m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeDeferBase btcdAMD64TxEncodeDefer.size)
    (write : UserSpan p.writable sp 48)
    (link : UserSpan p.writable (sp - 8) 8) (top : r 4 = sp) :
    CheckedArrives p ⟨btcdAMD64TxEncodeDeferBase + 35, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64SelectSendBase ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧
      t.regs 3 = sp + 16 ∧
      t.mem = storeLE 8 (storeLE 8 (storeLE 8 m (sp + 24) (r 6)) (sp + 32) (r 7))
        (sp - 8) (btcdAMD64TxEncodeDeferBase + 55)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 6) (safe.storeField 24 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 7) (safe.storeField 32 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, top]
  exact ⟨link, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
