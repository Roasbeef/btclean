import BtcLean.Impl.ISA.X86.VerifyUnlockModeArgument
import BtcLean.Impl.ISA.X86.VerifyUnlockWriterReply

/-!
  # The version buffered by x86-64 SignatureHash

  A first Write extends an initially empty stream. The old and
  incremental reply functions agree on this very call. Arbitrary
  contents of the service's four KiB scratch area are permitted.

  Checked claims:
  * The writer resumes at SignatureHash +262 with the version buffered.
  * All admitted first writes give the same input field and byte count.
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
  {method : UInt8}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}

variable {scratch : Memory}

/-- The independent signing bytes through the end of the version field. -/
def modePrefix (method : UInt8) (tx : Tx) (i : Nat) (hash signature : List UInt8) :
    List UInt8 :=
  (Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) tx.body i
    method.toUInt32).take 4

/-- The actual decision, nested constructor and version Write meet
at the same two call sites and the same initialized receiver. -/
structure ModeWritten (method : UInt8) (tx : Tx) (i : Nat) (coin : Coin)
    (hash signature key : List UInt8)
    (ptr address array : Word) (v u t d ctor back call : State)
    (scratch : Memory) (out : State) : Prop where
  /-- The selected signature ends in the same method. -/
  decision : LegacyDecision tx i coin hash signature key ptr address array method v u t d
  /-- The actual checked version path starts at this decision. -/
  version : ModeVersion method d ctor back call
  /-- The ordinary reply starts with this live empty receiver. -/
  writer : WriterReceipt [] (modePrefix method tx i hash signature) writerLink
    (coreAMD64SignatureHashBase + 262) scratch call out
  /-- The same state is the exact first-write reply. -/
  first : writeReply scratch call = some out

/-- Every scratch memory gives a response. Any admitted response to
this Write resumes with the selected transaction version buffered. -/
theorem ModeVersion.written
    (h : ModeVersion method d ctor back call)
    (route : LegacyDecision tx i coin hash signature key ptr address array method v u t d)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (scratch : Memory) :
    (∃ out, writeReply scratch call = some out) ∧
    ∀ out, writeReply scratch call = some out →
      ModeWritten method tx i coin hash signature key ptr address array v u t d ctor
        back call scratch out := by
  have init := h.initial
  rw [h.receiver.1] at init
  have header := (route.fields limits selected size bound).2.1.toHeaderAt
  have actual : ShaReply.argument call.mem (call.regs 6) (call.regs 2) =
      modePrefix method tx i hash signature := h.argument header _ _
  have len : (modePrefix method tx i hash signature).length = 4 := by
    rw [modePrefix, Core.Legacy.version_prefix]
    rfl
  obtain ⟨out, write⟩ :=
    h.entry.extend init.buffered actual (by rw [len]; decide) scratch
  have same : writeReply scratch call = some out :=
    (writerReply_initial h.initial).symm.trans write.reply
  refine ⟨⟨out, same⟩, ?_⟩
  intro y accepted
  obtain rfl := Option.some.inj (accepted.symm.trans same)
  exact ⟨route, h, write, same⟩

/-- The reached continuation has the original stack and receiver,
the full four-byte count and the independent preimage prefix. -/
theorem ModeWritten.result
    (h : ModeWritten method tx i coin hash signature key ptr address array v u t d ctor
      back call scratch out) :
    out.pc = coreAMD64SignatureHashBase + 262 ∧ out.regs 4 = hashSP ∧
    out.regs 0 = writerContext ∧ readLE out.mem (writerContext + 96) 8 = 4 ∧
    Core.Sha.Buffered out.mem writerContext (modePrefix method tx i hash signature) := by
  have data : Core.Sha.Buffered out.mem writerContext (modePrefix method tx i hash signature) :=
    h.writer.data
  refine ⟨h.writer.pc, h.writer.result.1, h.writer.result.2, ?_, data⟩
  rw [data.count, modePrefix, Core.Legacy.version_prefix]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
