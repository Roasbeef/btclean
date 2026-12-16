import BtcLean.Impl.ISA.RV64.ExecuteSigningEncodeEntry
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigClear

/-!
  # The transaction encoder frame on RV64

  Checked claims:
  * The guard admits the 160-byte frame and its argument saves.
  * The encoder spills the body, both writer words and two four-byte arguments.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}


/-- The encoder saves the callback link twice at the same address
and initializes the local fields before consulting its pool. -/
def serializerSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 0) (r 1)
  let m := storeLE 8 m (sp + 152) 0
  let m := storeLE 8 m (sp + 168) (r 10)
  let m := storeLE 4 m (sp + 192) (r 13)
  let m := storeLE 4 m (sp + 196) (r 14)
  let m := storeLE 8 m (sp + 184) (r 12)
  let m := storeLE 8 m (sp + 176) (r 11)
  let m := storeLE 1 m (sp + 71) 0
  let m := storeLE 8 m (sp + 72) 0
  storeLE 8 m (sp + 80) 0

/-- All ten distinct stores fit between the link and the encoding argument. -/
theorem serializerSaved_frame : Scan.Framed m (serializerSaved m sp r) sp 200 := by
  unfold serializerSaved
  iterate 10 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- With room for the frame, the real prologue reaches the pool load
after preserving the callback's link and all five arguments. -/
theorem serializerStart
    (mapped : Mapped btcdRV64TxEncodeBase btcdRV64TxEncode m)
    (ex : TextAccess p btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (safe : DisjointRead sp 200 btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (write : Span p.writable sp 200) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 160) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2 + -32).toNat) :
    CheckedArrives p ⟨btcdRV64TxEncodeBase, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBase + 72 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = serializerSaved m sp r) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block saved
  simp only [BitVec.reduceAdd, store64]
  apply frameStore saved safe write aligned (by decide) (by decide)
  intro next
  iterate 1
    rv_block next
    simp only [BitVec.reduceAdd, store64]
    apply frameStore next safe write aligned (by decide) (by decide)
    intro next
  rv_block next
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have protocol := next.afterStore 4 (r 13) (safe.storeField 192 4 (by decide))
  rv_block protocol
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have writer := protocol.afterStore 4 (r 14) (safe.storeField 196 4 (by decide))
  iterate 2
    rv_block writer
    simp only [BitVec.reduceAdd, store64]
    apply frameStore writer safe write aligned (by decide) (by decide)
    intro writer
  rv_block writer
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have flags := writer.afterStore 1 0 (safe.storeField 71 1 (by decide))
  iterate 2
    rv_block flags
    simp only [BitVec.reduceAdd, store64]
    apply frameStore flags safe write aligned (by decide) (by decide)
    intro flags
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
