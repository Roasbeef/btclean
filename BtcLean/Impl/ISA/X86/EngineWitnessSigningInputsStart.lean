import BtcLean.Impl.ISA.X86.EngineWitnessSigningInputsCursor

/-!
  # The first checked x86-64 encoder comparison

  Checked claims:
  * The successful input count write reaches the first comparison with the complete prior stream.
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
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The two measured slice saves read back the working pointer and count
and leave the same working header installed. -/
theorem WireBody.initial (ctx : WireBody tx i hash sig method ptr q m) :
    LoopInputs (inputsHeader m bodySP (signingSP + 72)) ctx.effective.inputs.val.length := by
  unfold LoopInputs inputsHeader
  rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
    readLE_store64, readLE_store64, ctx.count]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [DisjointRead.read_store, and_self]

/-- The checked return and caller loads supply the complete live
comparison for input zero with no new writer assumptions. -/
theorem InputCountAt.beginInputs (state : InputCountAt tx.body method q t d)
    (update : CompactUpdate scratch (Codec.encode tx.body.version) inputCountSP
      (btcdAMD64TxEncodeBodyBase + 325) (inputCount tx.body method) d v)
    (ctx : WireBody tx i hash sig method ptr q v.mem)
    (ready : WireWriter v.mem (SerializerInputs.bytes ctx.effective 0)) :
    ∃ s, CheckedTrace (hashAccess permissions) v s ∧
      InputCursor tx i hash sig method ptr q 0 s := by
  have img := SigningSerial.bodyEncoder ready.linked
  obtain ⟨pc, top, base, g, fs, lo, hi, ok, _⟩ := update.returned
  obtain ⟨_, bp, _, seg, _⟩ := state.call.caller
  obtain ⟨_, s, trace, loc, sp, saved, gor, tls, low, high, txp, tab, len, idx, mem⟩ :=
    serializerInputsStart (sp := bodySP) (ptr := signingSP + 72) (f := v.flags)
      (fs := v.fsBase) img.1 img.2.1 (readable (by decide)) (writable (by decide) (by decide))
      (readable (by decide)) (readable (by decide)) (separate (by decide) (by decide) (by decide))
      top ok ctx.saved.2.2.1
  rw [← pc] at trace
  have frame : Framed v.mem s.mem (bodySP + 88) 24 := mem.symm ▸ inputsHeader_frame _ _
  refine ⟨s, hashAccess_trace trace, ctx.stack frame (by decide) (by decide)
    (separate (by decide) (by decide) (by decide)), ready.stack frame (by decide) (by decide),
    ?_, Nat.zero_le _, loc, ⟨sp, saved.trans (base.trans bp), gor.trans g,
      tls.trans (fs.trans seg), low.trans lo, high.trans hi⟩,
    ⟨txp, ?_, len.trans ctx.count⟩, idx⟩
  · change LoopInputs s.mem ctx.effective.inputs.val.length
    rw [mem]; exact ctx.initial
  rw [frame _ _ (separate (by decide) (by decide) (by decide)), tab]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
