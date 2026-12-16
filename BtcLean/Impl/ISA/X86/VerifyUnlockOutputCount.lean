import BtcLean.Impl.ISA.X86.VerifyUnlockOutputCursor

/-!
  # Core's measured output count

  The test at +960 follows the actual mode through the output-vector
  endpoint reads. The writer receives the count in RSI, with the
  receiver already holding all inputs.

  Checked claims:
  * All three CompactSize cases return at the same measured link.
  * The count in R12 and the buffered output prefix survive every response.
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

variable {size : hash.length = 20}

/-- The checked count call and return into SignatureHash. -/
structure OutputCount (body : TxBody) (i : Nat) (coin : Coin) (hash signature : List UInt8)
    (size : hash.length = 20) (s out : State) (first second : Memory) : Prop where
  /-- The actual call state starts the complete linked CompactSize run. -/
  path : ∃ call, CheckedTrace permissions s call ∧
    readLE call.mem writerLink 8 = coreAMD64SignatureHashBase + 1929 ∧
    CompactRun call out body.outputs.val.length
      (inputBytes body i hash signature size body.inputs.val.length) first second
  /-- The stack and SHA receiver bound all changes. -/
  frame : OutputFrame s.mem out.mem
  /-- The helper returned to the measured test of the count. -/
  pc : out.pc = coreAMD64SignatureHashBase + 1929
  /-- The original output count is live and the stream is ready for the first record. -/
  live : OutputCursor body i coin hash signature size 0 out

/-- After all inputs, arbitrary scratch for both possible writes
leads to the checked return with the full output count buffered. -/
theorem InputsWritten.writeOutputCount
    (h : InputsWritten body i coin input hash signature size start s work extra)
    (src : OutputSource body i coin s.mem) (first second : Memory) :
    ∃ out, OutputCount body i coin hash signature size s out first second := by
  obtain ⟨top, txPtr, _, _, receiver, fs, df⟩ := h.live.regs
  have gap := (src.fields.2.toHeaderAt.sizes src.limits).2
  obtain ⟨_, call, path, pc, tls, mem, sp, tx, context, obj, n, count⟩ :=
    allOutputs (f := s.flags) (fs := s.fsBase) src.text.1 src.text.2
      txPtr top src.flags.2.2.2.2.2 (readable (by decide)) (readable (by decide))
      (writable (by decide) (by decide)) (by decide) gap src.limits.outputs
  rw [← h.pc] at path
  have slot : readLE call.mem writerLink 8 = coreAMD64SignatureHashBase + 1929 := by
    rw [mem, writerLink, Scan.read_eight]
  have push : OutputFrame s.mem call.mem := by rw [mem]; exact .link _ _
  have entry : CompactEntry call body.outputs.val.length
      (inputBytes body i hash signature size body.inputs.val.length) := by
    refine ⟨(src.after push).writers, pc, ⟨sp, ?_⟩,
      ⟨tls.trans fs, path.direction.trans df⟩, ⟨obj.trans receiver, count⟩,
      ⟨src.limits.outputs.trans (by decide), ?_⟩, ?_⟩
    · change (readLE call.mem writerLink 8).toNat < 2 ^ 47
      rw [slot]
      decide
    · have bounded := Spend.SerializerInputs.bound (method := 1) (i := i) (sig := signature)
        src.limits size body.inputs.val.length
      rw [inputBytes]
      split <;> omega
    rw [mem]
    exact h.live.stream.after (inputLinkFrame _ _).2
      (separate (by decide) (by decide) (by decide))
  obtain ⟨out, run⟩ := entry.run first second
  obtain ⟨_, done⟩ := run.exit
  obtain ⟨_, _, r12, r13, _, r15⟩ := done.kept
  have frame := push.trans (OutputFrame.compact done.frame)
  refine ⟨out, ⟨call, path, slot, run⟩, frame, done.caller.1.trans slot, src.after frame,
    ⟨done.caller.2, r15.trans tx, r13.trans (context.trans receiver), r12.trans n,
      done.thread⟩, ?_⟩
  rw [outputBytes, Core.Legacy.outputs_start src.valid]
  exact done.data

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
