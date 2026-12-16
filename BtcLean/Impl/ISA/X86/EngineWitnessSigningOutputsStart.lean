import BtcLean.Impl.ISA.X86.EngineWitnessSigningOutputsCursor

/-!
  # The first checked x86-64 output comparison

  Checked claims:
  * The successful output count write reaches the first comparison with the complete prior stream.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {output : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The measured count and pointer saves use two distinct words between
the spilled loop index and the original saved BP. -/
theorem outputsHeader_frame (m : Memory) (tx : Word) :
    Framed m (outputsHeader m bodySP tx) (bodySP + 88) 16 := by
  intro a k gap
  have high : DisjointRead (bodySP + 96) 8 a k := gap.storeField 8 8 (by decide)
  have low : DisjointRead (bodySP + 88) 8 a k := gap.storeField 0 8 (by decide)
  rw [outputsHeader, low.read_store, high.read_store]

/-- The two measured slice saves read back the working pointer and count
and leave the same working header installed. -/
theorem WireBody.firstOutput (ctx : WireBody tx i hash sig method ptr q m)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    LoopOutputs (outputsHeader m bodySP (signingSP + 72)) ctx.effective.outputs.val.length := by
  unfold LoopOutputs outputsHeader
  rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
    readLE_store64, readLE_store64, ctx.outputCount regular]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [DisjointRead.read_store, and_self]

/-- The checked return and caller loads supply the complete live
comparison for output zero with no new writer assumptions. -/
theorem OutputCountSent.beginOutputs
    (sent : OutputCountSent tx i hash sig method ptr q scratch u v) :
    ∃ s, CheckedTrace (hashAccess permissions) v s ∧
      OutputCursor tx i hash sig method ptr q 0 s := by
  have ctx := sent.ctx
  have ready := sent.ready
  have img := SigningSerial.bodyEncoder ready.linked
  obtain ⟨pc, top, base, g, fs, lo, hi, ok, _⟩ := sent.returned
  obtain ⟨_, s, trace, loc, sp, saved, gor, tls, low, high, txp, tab, len, idx, mem⟩ :=
    serializerOutputsStart (sp := bodySP) (ptr := signingSP + 72) (f := v.flags)
      (fs := v.fsBase) img.1 img.2.1 (readable (by decide)) (writable (by decide) (by decide))
      (readable (by decide)) (readable (by decide)) (separate (by decide) (by decide) (by decide))
      top ok ctx.saved.2.2.1
  rw [← pc] at trace
  have frame : Framed v.mem s.mem (bodySP + 88) 16 := mem.symm ▸ outputsHeader_frame _ _
  refine ⟨s, hashAccess_trace trace, ctx.stack frame (by decide) (by decide)
    (separate (by decide) (by decide) (by decide)), sent.regular,
    ready.stack frame (by decide) (by decide),
    ?_, Nat.zero_le _, loc, ⟨sp, saved.trans base, gor.trans g,
      tls.trans fs, low.trans lo, high.trans hi⟩,
    ⟨txp, ?_, len.trans (ctx.outputCount sent.regular)⟩, idx⟩
  · change LoopOutputs s.mem ctx.effective.outputs.val.length
    rw [mem]; exact ctx.firstOutput sent.regular
  rw [frame _ _ (separate (by decide) (by decide) (by decide)), tab]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
