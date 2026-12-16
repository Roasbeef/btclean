import BtcLean.Impl.ISA.X86.VerifyUnlockModeReach
import BtcLean.Impl.ISA.X86.EvalLegacyModeCount
import BtcLean.Impl.ISA.X86.VerifyUnlockCompactRun
import BtcLean.Impl.ISA.Core.LegacyCount

/-!
  # Core's legacy input count at the reached writer

  Without ANYONECANPAY the path reads both endpoints of the same input
  vector used for the signature decision. The checked arithmetic recovers
  its count before the CompactSize call.

  Checked claims:
  * The entered helper receives the effective transaction input count,
    the original four-byte version buffer and the real return link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Compact
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

open Eval.LegacyHash (countLocal countResume countBP)

variable {method : UInt8}

/-- The measured call from SignatureHash +262 to the CompactSize writer. -/
structure ModeCountCall (method : UInt8) (s start : State) (n i : Nat) : Prop where
  /-- Execution runs from the first SHA response to this count helper. -/
  path : CheckedTrace permissions s start
  /-- The caller pushes the appropriate return link for the selected mode. -/
  mem : start.mem = storeLE 8 (countLocal s.mem hashSP method n) writerLink
    (coreAMD64SignatureHashBase + countResume method)
  /-- The callee retains RBP, index, transaction, script and SHA context. -/
  kept : start.regs 5 = countBP method n ∧ start.regs 14 = word i ∧ start.regs 15 = transaction ∧
    start.regs 3 = scriptCode ∧ start.regs 13 = writerContext

/-- The local count and pushed link occupy just the first 40 bytes
starting at the SignatureHash call slot. -/
theorem ModeCountCall.frame (h : ModeCountCall method s start n i) :
    Scan.Framed s.mem start.mem writerLink 40 := by
  intro a k gap
  have count : DisjointRead (hashSP + 28) 4 a k := gap.storeField 36 4 (by decide)
  have link : DisjointRead writerLink 8 a k := by simpa using gap.storeField 0 8 (by decide)
  rw [h.mem, link.read_store, countLocal]
  split
  · rfl
  exact count.read_store ..

/-- The actual vector bounds in the selected caller yield a helper entry
with the effective count in RSI and the version still buffered in RDI. -/
theorem ModeWritten.countCall
    (h : ModeWritten method tx i coin hash signature key ptr address array v u t d ctor
      back call scratch s)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ start, ModeCountCall method s start (Core.Legacy.inputCount tx.body method.toUInt32) i ∧
      CompactEntry start (Core.Legacy.inputCount tx.body method.toUInt32)
        (modePrefix method tx i hash signature) := by
  let _ := Core.Legacy.caller tx i coin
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
