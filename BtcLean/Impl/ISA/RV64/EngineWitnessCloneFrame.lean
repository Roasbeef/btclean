import BtcLean.Impl.ISA.RV64.EngineWitnessCloneReply

/-!
  # Framing the transaction copy

  The source transaction, client code and digest frame are all below
  the first new table. Stores to the copy frame and arbitrary allocator
  scratch preserve the original readable bytes outside that interval.

  Checked claims:
  * The prologue preserves the signing link between the helper's
    frame and its argument slot.
  * Typed replies preserve the signing link, the complete helper
    frame, all previous buffers and the external client reads.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {site : CloneArray} {n : Nat} {p : Permissions} {a b c : State}
  {space : TxCopy.Allocation p site.base (site.width * n)} {scratch m heap out : Memory}

/-- The frame includes all private scratch and the copy argument
slot. The signing method's own link is explicitly preserved. -/
def CloneFrame (m heap : Memory) : Prop :=
  Core.Heap.Preserved permissions.readable 0x7000 (cloneSP.toNat - 0x7000 + 248) m heap ∧
  readLE heap signingSP 8 = readLE m signingSP 8

/-- Successive copy or runtime actions preserve the same source bytes. -/
theorem CloneFrame.trans (first : CloneFrame m heap) (last : CloneFrame heap out) :
    CloneFrame m out :=
  ⟨first.1.trans last.1, last.2.trans first.2⟩

/-- Local helper stores with no signing-link write preserve this frame. -/
theorem CloneFrame.stack (frame : Framed m heap cloneSP 248)
    (link : readLE heap signingSP 8 = readLE m signingSP 8) : CloneFrame m heap := by
  refine ⟨fun x n _ gap => ?_, link⟩
  have outside := gap.storeField (cloneSP.toNat - 0x7000) 248 (by omega)
  rw [show (0x7000 : Word) + BitVec.ofNat 64 (cloneSP.toNat - 0x7000) = cloneSP by decide]
    at outside
  exact frame x n outside

/-- The fixed transaction layout and installed code are among the retained reads. -/
theorem CloneFrame.kept (frame : CloneFrame m heap) : Core.Heap.Preserved live old 296 m heap :=
  fun x k held gap => frame.1 _ _ (held.mono (fun _ h => h.1.trans_le (by decide)))
    (outside (by decide) (by decide) held gap)

/-- The saved argument and local zero stores miss the signing link. -/
theorem CloneReserve.kept (start : CloneReserve n c a) : CloneFrame c.mem a.mem := by
  apply CloneFrame.stack start.frame
  rw [start.mem, cloneSaved]
  iterate 4 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]

/-- The grant preserves every original read outside the private stack,
including the return link already saved by the signing method. -/
theorem CloneReply.kept (answer : CloneReply site n space scratch a b) :
    CloneFrame a.mem b.mem := by
  have bound : 0x4070000 ≤ site.base.toNat := by cases site <;> decide
  constructor
  · intro x k held gap
    apply answer.caller.2.2.2.read
    refine ⟨held.1, fun j hj => ⟨(held.2 j hj).trans_le bound, ?_⟩⟩
    exact le_trans (Nat.le_add_right _ _) (gap j hj)
  exact answer.caller.2.2.2.read (bufferCaller (by decide) (by decide)
    ((by decide : signingSP.toNat + 8 ≤ 0x4070000).trans bound))

/-- Saved stack arguments and previously populated buffers below the
current destination retain their actual words through this response. -/
theorem CloneReply.read (answer : CloneReply site n space scratch a b)
    {x : Word} {w : Nat} (lo : cloneSP.toNat ≤ x.toNat) (hi : x.toNat + w ≤ site.base.toNat) :
    readLE b.mem x w = readLE a.mem x w :=
  answer.caller.2.2.2.read (bufferCaller (by decide) lo hi)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
