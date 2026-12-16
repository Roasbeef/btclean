import BtcLean.Impl.ISA.RV64.ExecuteSerializerSlice

/-!
  # The deferred RV64 buffer return

  Checked claims:
  * The encoder reloads the channel and captures the eight-byte slice.
  * The linked method and the closure address are stored before arming the flag.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The serializer stores the code pointer, channel and slice
before publishing the closure and arming the byte at +71. -/
def serializerDeferred (m : Memory) (sp ptr chan : Word) : Memory :=
  let m := storeLE 8 m (sp + 88) btcdRV64TxEncodeDeferBase
  let m := storeLE 8 m (sp + 96) chan
  let m := storeLE 8 m (sp + 112) 8
  let m := storeLE 8 m (sp + 120) 8
  let m := storeLE 8 m (sp + 104) ptr
  let m := storeLE 8 m (sp + 152) (sp + 88)
  storeLE 1 m (sp + 71) 1

/-- The real closure code and channel are obtained through the
linked address calculations. All three slice words remain live. -/
theorem serializerArm
    (mapped : Mapped btcdRV64TxEncodeBase btcdRV64TxEncode m)
    (ex : TextAccess p btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (safe : DisjointRead sp 160 btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (write : Span p.writable sp 160) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (slot : DataAccess p.readable btcdRV64BinarySerializer 8)
    (len : r 16 = 8) (cap : r 6 = 8) :
    CheckedArrives p ⟨btcdRV64TxEncodeBase + 142, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBase + 180 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = r 5 ∧ t.regs 6 = 8 ∧ t.regs 16 = 8 ∧
      t.mem = serializerDeferred m sp (r 5) (readLE m btcdRV64BinarySerializer 8)) := by
  rv_block mapped
  simp only [top, BitVec.reduceAdd, store64]
  refine ⟨slot, ?_⟩
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro next
  iterate 5
    rv_block next
    simp only [top, BitVec.reduceAdd, store64]
    apply frameStore next safe write aligned (by decide) (by decide)
    intro next
  rv_block next
  simp only [top, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, top, rfl, rfl, cap, len, ?_⟩
  rw [len, cap]
  rfl

end BtcLean.Impl.ISA.RV64.Execute
