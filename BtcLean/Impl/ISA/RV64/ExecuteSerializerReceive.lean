import BtcLean.Impl.ISA.RV64.ExecuteSerializerStart

/-!
  # The RV64 serializer receive call

  Checked claims:
  * The encoder reads the linked global channel address.
  * It clears a three-word destination and calls the nonblocking receiver.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The incoming slice pointer, length and capacity start at zero. -/
def emptyElement (m : Memory) (sp : Word) : Memory :=
  let m := storeLE 8 m (sp + 128) 0
  let m := storeLE 8 m (sp + 136) 0
  storeLE 8 m (sp + 144) 0

/-- Clearing the element changes only the 24 bytes before the result slot. -/
theorem emptyElement_frame : Scan.Framed m (emptyElement m sp) (sp + 128) 24 := by
  intro a n gap
  have z := gap.storeField 0 8 (by decide)
  have y := gap.storeField 8 8 (by decide)
  have x := gap.storeField 16 8 (by decide)
  rw [BitVec.add_assoc] at z y x
  erw [emptyElement, x.read_store, y.read_store, z.read_store]

/-- The linked global is loaded before clearing the receive destination.
The call passes that word and the address of the empty slice to the
runtime via the installed trampoline. -/
theorem serializerReceive
    (mapped : Mapped btcdRV64TxEncodeBase btcdRV64TxEncode m)
    (ex : TextAccess p btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (safe : DisjointRead sp 200 btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (write : Span p.writable sp 200) (aligned : sp.toNat % 8 = 0)
    (jump : Mapped btcdRV64SelectRecvTrampolineBase btcdRV64SelectRecvTrampoline m)
    (jumpEx : TextAccess p btcdRV64SelectRecvTrampolineBase btcdRV64SelectRecvTrampoline.size)
    (gap : DisjointRead sp 200 btcdRV64SelectRecvTrampolineBase btcdRV64SelectRecvTrampoline.size)
    (top : r 2 = sp) (slot : DataAccess p.readable btcdRV64BinarySerializer 8) :
    CheckedArrives p ⟨btcdRV64TxEncodeBase + 72, r, m⟩ (fun t =>
      t.pc = btcdRV64SelectRecvBase ∧ t.regs 1 = btcdRV64TxEncodeBase + 92 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = sp + 128 ∧
      t.regs 11 = readLE m btcdRV64BinarySerializer 8 ∧ t.mem = emptyElement m sp) := by
  rv_block mapped
  rw [top]
  simp only [BitVec.reduceAdd, store64]
  refine ⟨slot, ?_⟩
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro next
  iterate 2
    rv_block next
    simp only [top, BitVec.reduceAdd, store64]
    apply frameStore next safe write aligned (by decide) (by decide)
    intro next
  rv_block next
  have stub := (emptyElement_frame (m := m) (sp := sp)).mapped
    (gap.storeField 128 24 (by decide)) jump
  rv_block stub
  exact ⟨_, .refl, rfl, rfl, top, rfl, congrArg (· + 128) top, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
