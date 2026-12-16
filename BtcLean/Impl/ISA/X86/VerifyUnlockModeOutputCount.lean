import BtcLean.Impl.ISA.X86.EvalLegacyModeOutputCount
import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputCursor

/-!
  # Writing the effective output count

  An empty vector and NONE both encode zero but use different
  return sites. The actual saved link distinguishes them.

  Checked claims:
  * Every permitted CompactSize reply updates the measured stream with
    the count selected by the earlier method word.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}
variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}
open Core.Legacy (inputPrefix selectedInput_valid)

variable {choices : Nat → Fin 5 → Memory} {size : hash.length = 20} {finish : State}

/-- The reached CompactSize call and return with both private choices. -/
structure ModeOutputCount (method : UInt8) (body : TxBody) (i : Nat) (coin : Coin)
    (hash signature : List UInt8) (size : hash.length = 20) (s out : State)
    (first second : Memory) : Prop where
  /-- The link and count on entry are those supplied by the caller. -/
  path : ∃ call, CheckedTrace permissions s call ∧
    readLE call.mem writerLink 8 = coreAMD64SignatureHashBase + outputResume method ∧
    CompactRun call out (Core.Legacy.outputCount body i method.toUInt32)
      (modeBytes method body i hash signature size (inputCount body method.toUInt32)) first second
  /-- The stack and SHA receiver bound all changes. -/
  frame : OutputFrame s.mem out.mem
  /-- The helper resumed the output loop or lock time. -/
  pc : out.pc = coreAMD64SignatureHashBase + outputResume method
  /-- The receiver now holds the count as well as the preceding fields. -/
  live : ModeOutputCursor method body i coin hash signature size 0 out

/-- The reached output count response depends on the actual method,
selected index and transaction for every pair of writer choices. -/
theorem ModeInputsWritten.writeOutputCount
    (h : ModeInputsWritten method body i coin hash signature size choices start s)
    (src : ModeOutputSource method body i coin s.mem)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (first second : Memory) :
    ∃ out, ModeOutputCount method body i coin hash signature size s out first second := by
  obtain ⟨top, txPtr, _, _, receiver, fs, df⟩ := h.live.regs
  have gap := (src.fields.2.toHeaderAt.sizes src.limits).2
  obtain ⟨_, call, path, pc, tls, mem, sp, tx, context, obj, count, n⟩ :=
    modeOutputCount (f := s.flags) (fs := s.fsBase) src.text.1 src.text.2
      txPtr top src.flags.2.2.2.2.2 src.flags.1 (readable (by decide)) (readable (by decide))
      (readable (by decide)) (writable (by decide) (by decide)) (by decide)
      gap src.limits.outputs regular
  rw [← h.pc] at path
  have slot : readLE call.mem writerLink 8 = coreAMD64SignatureHashBase + outputResume method := by
    rw [mem, writerLink, Scan.read_eight]
  have push : OutputFrame s.mem call.mem := by rw [mem]; exact .link _ _
  have entry : CompactEntry call (Core.Legacy.outputCount body i method.toUInt32)
      (modeBytes method body i hash signature size (inputCount body method.toUInt32)) := by
    have fits := (Core.Legacy.outputCount_valid regular).trans src.limits.outputs
    refine ⟨(src.after push).writers, pc, ⟨sp, ?_⟩,
      ⟨tls.trans fs, path.direction.trans df⟩, ⟨obj.trans receiver, count⟩,
      ⟨fits.trans (by decide), ?_⟩, ?_⟩
    · change (readLE call.mem writerLink 8).toNat < 2 ^ 47
      rw [slot, outputResume]
      split <;> decide
    · have bounded := Spend.SerializerInputs.bound (method := method.toUInt32)
        (i := i) (sig := signature) src.limits size (inputCount body method.toUInt32)
      rw [modeBytes]
      split <;> omega
    rw [mem]
    exact h.live.stream.after (inputLinkFrame _ _).2
      (separate (by decide) (by decide) (by decide))
  obtain ⟨out, run⟩ := entry.run first second
  obtain ⟨_, done⟩ := run.exit
  obtain ⟨_, _, r12, r13, _, r15⟩ := done.kept
  have frame := push.trans (OutputFrame.compact done.frame)
  refine ⟨out, ⟨call, path, slot, run⟩, frame, done.caller.1.trans slot, src.after frame,
    ⟨done.caller.2, r15.trans tx, r13.trans (context.trans receiver),
      fun yes => r12.trans (n yes), done.thread⟩, ?_⟩
  rw [modeOutputBytes, Core.Legacy.output_start src.valid regular]
  exact done.data

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
