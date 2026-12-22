import BtcLean.Impl.ISA.X86.VerifySavedPairMethodWriterData
import BtcLean.Impl.ISA.X86.VerifyUnlockModeCountFrame
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDigestFrame

/-!
  # The flagged signing stream through the input count

  The actual method chooses the full or selected input count. Use the
  reached vector header and the existing CompactSize routine on the
  same writer that just consumed the version.

  Checked claims:
  * The selected count and version reach the CompactSize writer together.
  * Every pair of scratch memories yields a checked helper return.
  * The parent checker and saved stack survive that return.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open Eval.Compact
open Eval.LegacyHash (countResume)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d ctor back call s start out : State}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {scratch : Memory}
  {first second : Memory}

/-- The actual vector bounds in the selected caller yield a helper entry
with the effective count in RSI and the version still buffered in RDI. -/
theorem MethodWritten.countCall
    (h : MethodWritten flags tx i coin hash signature key ptr address method
      origin target u t d ctor back call scratch s)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ start, ModeCountCall method s start (Core.Legacy.inputCount tx.body method.toUInt32) i ∧
      CompactEntry start (Core.Legacy.inputCount tx.body method.toUInt32)
        (modePrefix method tx i hash signature) := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨code, ex, arg, idx, script, ctx, mask, fs, df⟩ := h.continuation
  obtain ⟨pc, top, _, _, data⟩ := h.result
  have gap := ((h.fields limits selected size bound).2.toHeaderAt.sizes limits).1
  obtain ⟨_, start, path, entry, tls, mem, sp, txPtr, pos, bx, r13, obj, bp, count⟩ :=
    Eval.LegacyHash.modeCount (f := s.flags) (fs := s.fsBase) (body := tx.body)
      code ex arg top mask
      (readable (by decide)) (writable (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) gap limits.inputs
  rw [← pc] at path
  have step : ModeCountCall method s start (Core.Legacy.inputCount tx.body method.toUInt32) i :=
    ⟨path, mem, bp, pos.trans idx, txPtr, bx.trans script, r13.trans ctx⟩
  have delta : Scan.Framed d.mem start.mem (scratchAt compactLink) 4896 := by
    intro a k sep
    exact (step.frame a k (sep.storeField 4160 40 (by decide))).trans
      (h.frame a k (sep.storeField 64 4832 (by decide)))
  have small : Core.Legacy.inputCount tx.body method.toUInt32 ≤ 2 ^ 15 := by
    unfold Core.Legacy.inputCount
    split
    · decide
    exact limits.inputs
  have images := (h.decision.memory size bound).source.compactImages size
  refine ⟨start, step, images.after delta, entry, ⟨sp, ?_⟩,
    ⟨tls.trans fs, step.path.direction.trans df⟩, ⟨obj.trans ctx, count⟩,
    ⟨small.trans (by decide), ?_⟩,
    data.after step.frame (separate (by decide) (by decide) (by decide))⟩
  · change (readLE start.mem writerLink 8).toNat < 2 ^ 47
    rw [mem, writerLink, Scan.read_eight, countResume]
    split <;> decide
  rw [modePrefix, Core.Legacy.version_prefix]
  rw [ite_eq_left (show (Core.Legacy.inputCount tx.body method.toUInt32) < 65536 from
    lt_of_le_of_lt small (by decide))]
  exact show 4 + 3 < 2 ^ 64 by decide

/-- Any admitted version response and any subsequent scratch memories
give a linked return from the CompactSize input-count writer. -/
theorem MethodWritten.writeCount
    (h : MethodWritten flags tx i coin hash signature key ptr address method
      origin target u t d ctor back call scratch s)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (first second : Memory) :
    ∃ start out, ModeCountWritten method tx i hash signature s start out first second := by
  obtain ⟨start, request, entry⟩ := h.countCall limits selected size bound
  obtain ⟨out, run⟩ := entry.run first second
  exact ⟨start, out, request, run⟩

/-- Both CompactSize exits preserve the original flagged caller,
including the optional P2SH copy and the checker's saved flag bits. -/
theorem MethodWritten.countCaller
    (h : MethodWritten flags tx i coin hash signature key ptr address method
      origin target u t d ctor back call scratch s)
    (count : ModeCountWritten method tx i hash signature s start out first second)
    (good : Spend.HasKeyShape key) :
    CheckCaller flags signature key origin out.mem ∧
      readLE out.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags := by
  have changes : DigestChanges d.mem out.mem := fun _ _ gap _ =>
    (count.frame _ _ (gap.storeField 48 4896 (by decide))).trans
      (h.frame _ _ (gap.storeField 112 4832 (by decide)))
  obtain ⟨caller, saved, _⟩ := h.decision.caller changes good
  exact ⟨caller, saved⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
