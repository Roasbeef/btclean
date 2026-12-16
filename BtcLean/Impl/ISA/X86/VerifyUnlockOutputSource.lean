import BtcLean.Impl.ISA.X86.VerifyUnlockOutputFrame

/-!
  # The transaction and code after the input loop

  Output serialization no longer needs the input index in R14 or
  the processed script in RBX. The index, method, digest destination
  and transaction remain available at their original memory addresses.

  Checked claims:
  * The same caller supplies the output vector and both writer images.
  * The full nested writer footprint leaves those fields intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

/-- Read-only fields needed from the prior path through all outputs. -/
structure OutputSource (body : TxBody) (i : Nat) (coin : Coin) (m : Memory) : Prop where
  /-- The complete transaction lies in the checked region. -/
  limits : Spend.TxLimits body
  /-- The signing index identifies an input in that transaction. -/
  valid : i < body.inputs.val.length
  /-- Both supplied caller intervals retain their bytes. -/
  caller : Tokenizer.Keeps Core.Legacy.region (Core.Legacy.image body i coin) m
  /-- SignatureHash remains executable. -/
  text : Mapped coreAMD64SignatureHashBase coreAMD64SignatureHash m ∧
    UserSpan permissions.executable coreAMD64SignatureHashBase coreAMD64SignatureHash.size
  /-- The count and SHA writers have their loaded executable bodies. -/
  writers : CompactImages m
  /-- The output writer, SHA finalizer and reset also remain executable. -/
  images : OutputImages m
  /-- The original signing choices, method and destination remain saved. -/
  flags : InputFlags m i
  /-- The status of the original guard agrees with the TLS word. -/
  guard : readLE m (hashSP + 728) 8 = readLE m 0x6028 8

/-- The live caller recovers the original checker and every transaction row. -/
theorem OutputSource.fields (h : OutputSource body i coin m) :
    Core.CheckerFields m checker transaction i coin.output.value.toBitVec ∧ BodyAt m body :=
  Core.Legacy.fields h.limits (List.getElem?_eq_getElem h.valid) h.caller

/-- Every complete output write keeps the selected caller, flags and guard. -/
theorem OutputSource.after (h : OutputSource body i coin m) (frame : OutputFrame m heap) :
    OutputSource body i coin heap := by
  have wr := countWritable true
  refine ⟨h.limits, h.valid, fun a inside =>
    (frame.caller a inside).trans (h.caller a inside),
    ⟨frame.span.mapped (Eval.Payload.textAway wr h.text.2) h.text.1, h.text.2⟩,
    h.writers.after frame.span wr, h.images.after frame.span wr, ?_, ?_⟩
  · unfold OutputFrame at frame
    simpa (disch := exact separate (by decide) (by decide) (by decide)) only
      [InputFlags, frame] using h.flags
  rw [frame.span _ 8 (separate (by decide) (by decide) (by decide)), h.guard,
    frame.span _ 8 (separate (by decide) (by decide) (by decide))]

/-- The selected invocation supplies all linked images and the live fields
at the actual end of the input loop. -/
theorem InputsWritten.outputSource {size : hash.length = 20}
    (h : InputsWritten tx.body i coin input hash signature size out y work extra)
    (version : VersionWritten tx i coin hash signature key ptr address array
      v u t d ctor back call scratch s)
    (count : CountWritten tx i hash signature s start out first second)
    (bound : signature.length ≤ 520) : OutputSource tx.body i coin y.mem := by
  let _ := Core.Legacy.caller tx i coin
  have frame : Scan.Framed d.mem y.mem (scratchAt compactLink) 4896 := by
    intro a k gap
    exact (h.frame a k gap).trans ((count.frame a k gap).trans
      (version.frame a k (gap.storeField 64 4832 (by decide))))
  have src := h.live.source
  exact ⟨src.limits, src.valid, src.caller, src.text, src.writers,
    ((version.decision.memory size bound).source.outputImages size).after frame
      (writable (by decide) (by decide)), h.live.flags, src.guard⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
