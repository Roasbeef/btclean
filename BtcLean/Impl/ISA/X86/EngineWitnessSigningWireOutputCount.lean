import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputData
import BtcLean.Impl.ISA.X86.ExecuteSerializerOutputCount

/-!
  # The effective x86-64 output count call

  Checked claims:
  * The live body supplies the count at the measured argument address.
  * The pushed continuation and all seven arguments reach the CompactSize writer.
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

/-- The post-input call presents the measured count to the same
CompactSize writer and uses the same scratch allocation. -/
structure OutputCountCall (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q s : State) : Prop where
  /-- The selected body remains intact. -/
  ctx : WireBody tx i hash sig method ptr q s.mem
  /-- The SHA receiver has the complete input prefix. -/
  ready : WireWriter s.mem (Codec.encode tx.body.version ++ Codec.encode ctx.effective.inputs)
  /-- The measured writer arguments include the effective output count. -/
  entry : CompactEntry inputCountSP (btcdAMD64TxEncodeBodyBase + 539)
    ctx.effective.outputs.val.length s
  /-- The protocol argument is the original zero value. -/
  protocol : s.regs 1 = 0
  /-- The caller retains its actual frame pointer and segment. -/
  caller : s.regs 5 = bodySP + 112 ∧ s.fsBase = q.fsBase

/-- The working header supplies the output count at offset forty. -/
theorem WireBody.outputCount (ctx : WireBody tx i hash sig method ptr q m)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    readLE m (signingSP + 72 + 40) 8 = word ctx.effective.outputs.val.length := by
  rw [(ctx.outputLength regular).1]
  exact (ctx.frame.serializerHeader ctx.data.header).size

/-- The successful loop exit reaches the measured CompactSize call,
with output length, writer, protocol and scratch reloaded from the caller. -/
theorem InputsComplete.send (done : InputsComplete tx i hash sig method ptr q u)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ s, CheckedTrace (hashAccess permissions) u s ∧
      OutputCountCall tx i hash sig method ptr q s := by
  have img := SigningSerial.bodyEncoder done.ready.linked
  obtain ⟨top, base, g, fs, lo, hi⟩ := done.caller
  obtain ⟨_, s, trace, pc, sp, bp, gor, seg, low, high, count, tab, obj, proto, data, len,
    cap, stores⟩ :=
    serializerOutputCount (sp := bodySP) (ptr := signingSP + 72) (f := u.flags)
      (fs := u.fsBase) img.1 img.2.1 (readable (by decide)) (writable (by decide) (by decide))
      (readable (by decide)) top done.source
  rw [← done.pc] at trace
  have frame : Framed u.mem s.mem (bodySP - 8) 8 := by
    rw [stores]; exact fun _ _ gap => gap.read_store _ _
  have ctx := done.ctx.stack frame (by decide) (by decide) (separate (by decide) (by decide)
    (by decide))
  obtain ⟨_, _, _, itab, dig, zero, _, buf, length, full⟩ := done.ctx.saved
  rw [zero] at proto
  refine ⟨s, hashAccess_trace trace, ctx, done.ready.stack frame (by decide) (by decide),
    ⟨pc, ⟨?_, by decide⟩, ⟨sp, gor.trans g, low.trans lo, high.trans hi⟩,
      ⟨tab.trans itab, obj.trans dig⟩,
      ⟨count.trans (done.ctx.outputCount regular),
        lt_of_le_of_lt (done.ctx.outputLength regular).2 (by decide)⟩,
      ⟨data.trans buf, len.trans length, cap.trans full⟩, by decide⟩,
    proto, bp.trans base, seg.trans fs⟩
  rw [stores, sp, Scan.read_eight]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
