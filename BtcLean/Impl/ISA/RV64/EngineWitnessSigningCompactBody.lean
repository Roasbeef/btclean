import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCompactKept

/-!
  # The RV64 encoder context across nested writes

  Checked claims:
  * An intact upper caller span and two fixed words retain the body.
  * The count update supplies those facts at the actual frame offsets.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {sp link : Word} {n : Nat}

/-- The body encoder and the temporary slice are outside
the protected source, image and guard reads. -/
theorem BodyFrame.kept (frame : BodyFrame m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  intro a k access safe
  apply frame _ _ (outside (by decide) (by decide) access safe)
  intro j hj
  have low := (access.2 j hj).1
  have high : 0x4000000 ≤ buffer.toNat := by decide
  have top : buffer.toNat + 8 ≤ 2 ^ 64 := by decide
  rw [BitVec.toNat_sub]
  omega

/-- Reads between the upper boundary and the digest are unchanged. -/
theorem WireAbove.read {limit : Nat} (same : WireAbove m heap limit) {a : Word} {k : Nat}
    (lo : limit ≤ a.toNat) (hi : a.toNat + k ≤ hashPtr.toNat) :
    readLE heap a k = readLE m a k := same lo hi

/-- The caller's live data has two low words and the intact area
starting at the encoder's own link. Its arrays and scripts are
read from the same post-state. -/
theorem WireBody.restore (ctx : WireBody baseMem tx i h sig method ptr m)
    (keep : Core.Heap.Preserved live old 296 m heap)
    (above : WireAbove m heap serializerSP.toNat)
    (saved : readLE heap bodySP 8 = readLE m bodySP 8)
    (flag : readLE heap (bodySP + 96) 8 = readLE m (bodySP + 96) 8)
    (data : SerializerData tx.body i method ptr
      (LegacyInputs.keyHashScript h sig ctx.size) heap) :
    WireBody baseMem tx i h sig method ptr heap := by
  refine ⟨?_, ?_, ?_, flag.trans ctx.flag, ctx.size, ctx.source, ctx.space, data,
    ctx.support.after keep (fun lo hi => above (le_trans (by decide) lo) hi)⟩
  · have slots := ctx.saved
    unfold BodySlots at slots ⊢
    simp only [show bodySP + 0 = bodySP from BitVec.add_zero _] at slots ⊢
    simp (disch := decide) only [saved, above.read]
    exact slots
  · have prev := ctx.slots
    constructor
    all_goals rw [above.read (by decide) (by decide)]
    exacts [prev.link, prev.outer, prev.tx, prev.table, prev.receiver, prev.protocol,
      prev.mode, prev.tag]
  unfold ActiveDefer
  simp (disch := decide) only [above.read]
  exact ctx.active

/-- The CompactSize helper reserves 40 bytes immediately below its caller. -/
def inputCountSP : Word := bodySP - 40

/-- Both count-writing stages preserve every protected read,
including the guard and each earlier instruction image. -/
theorem CompactUpdate.kept (run : CompactUpdate scratch prior sp link n s v) :
    Core.Heap.Preserved live old 296 s.mem v.mem := by
  obtain ⟨t, u, sent, _, reply, exit⟩ := run.path
  have lo := run.entry.room.1
  have hi := run.entry.room.2.1
  rw [exit.mem]
  exact (sent.bodyFrame run.entry).kept.trans
    (reply.driver sent.caller.1 sent.args.1 (by omega) (by omega)).kept

/-- The count helper's outgoing spills end at body offset 48.
The gap in those spills retains the actual body link at offset zero. -/
theorem CompactUpdate.restore (run : CompactUpdate scratch prior inputCountSP link n s v)
    (ctx : WireBody baseMem tx i h sig method ptr s.mem) (limits : TxLimits tx.body) :
    WireBody baseMem tx i h sig method ptr v.mem := by
  apply ctx.restore run.kept _ _ _ (run.data limits ctx.source ctx.data)
  · intro a k lo hi
    exact run.above ((by decide : inputCountSP.toNat + 88 ≤ serializerSP.toNat).trans lo) hi
  · exact run.links.2
  exact run.above (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
