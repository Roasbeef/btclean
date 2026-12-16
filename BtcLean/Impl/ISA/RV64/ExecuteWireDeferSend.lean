import BtcLean.Impl.ISA.RV64.ExecuteWireDeferStart

/-!
  # The RV64 deferred buffer send

  Checked claims:
  * The actual closure supplies the channel and the triple copied to the sending element.
  * The linked trampoline preserves both arguments and the +52 link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The sender copies all three closure fields in their measured order. -/
def sendElement (m : Memory) (sp ptr : Word) : Memory :=
  let heap := storeLE 8 m (sp + 24) (readLE m (ptr + 16) 8)
  let heap := storeLE 8 heap (sp + 32) (readLE m (ptr + 24) 8)
  storeLE 8 heap (sp + 40) (readLE m (ptr + 32) 8)

/-- The sender writes only the final 24 bytes of the frame. -/
theorem sendElement_frame (m : Memory) (sp ptr : Word) :
    Scan.Framed m (sendElement m sp ptr) (sp + 24) 24 := by
  intro a n gap
  have third := gap.storeField 16 8 (by decide)
  have second := gap.storeField 8 8 (by decide)
  have first : DisjointRead (sp + 24) 8 a n := fun j hj => le_trans (by decide) (gap j hj)
  rw [BitVec.add_assoc] at third second
  erw [sendElement, third.read_store, second.read_store, first.read_store]

/-- The channel and the newly written element reach the runtime helper
through its checked trampoline. The original release link is +52. -/
theorem wireDeferSend
    (mapped : Mapped btcdRV64TxEncodeDeferBase btcdRV64TxEncodeDefer m)
    (ex : TextAccess p btcdRV64TxEncodeDeferBase btcdRV64TxEncodeDefer.size)
    (safe : DisjointRead sp 48 btcdRV64TxEncodeDeferBase btcdRV64TxEncodeDefer.size)
    (write : Span p.writable sp 48) (aligned : sp.toNat % 8 = 0)
    (jump : Mapped btcdRV64SelectSendTrampolineBase btcdRV64SelectSendTrampoline m)
    (jumpEx : TextAccess p btcdRV64SelectSendTrampolineBase btcdRV64SelectSendTrampoline.size)
    (gap : DisjointRead sp 48 btcdRV64SelectSendTrampolineBase btcdRV64SelectSendTrampoline.size)
    (read : Span p.readable (r 26) 40) (alignedPtr : (r 26).toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64TxEncodeDeferBase + 24, r, m⟩ (fun t =>
      t.pc = btcdRV64SelectSendBase ∧ t.regs 1 = btcdRV64TxEncodeDeferBase + 52 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = readLE m (r 26 + 8) 8 ∧
      t.regs 11 = sp + 24 ∧ t.mem = sendElement m sp (r 26)) := by
  rv_block mapped
  simp only [top, BitVec.reduceAdd, store64]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Spend.rvSlot read alignedPtr (by decide) (by decide) (by decide)
  · exact Spend.rvSlot read alignedPtr (by decide) (by decide) (by decide)
  · exact Spend.rvSlot read alignedPtr (by decide) (by decide) (by decide)
  · exact Spend.rvSlot read alignedPtr (by decide) (by decide) (by decide)
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro next
  iterate 2
    rv_block next
    simp only [top, BitVec.reduceAdd, store64]
    apply frameStore next safe write aligned (by decide) (by decide)
    intro next
  rv_block next
  have stub := (sendElement_frame m sp (r 26)).mapped (gap.storeField 24 24 (by decide)) jump
  rv_block stub
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, congrArg (· + 24) top, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
