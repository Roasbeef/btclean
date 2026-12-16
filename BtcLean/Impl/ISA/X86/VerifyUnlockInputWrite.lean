import BtcLean.Impl.ISA.X86.VerifyUnlockInputPort

/-!
  # The ordinary input loop after each writer response

  The checked caller and the incremental SHA service share one
  concrete register file. Each admitted response returns to the
  measured link and writes precisely the indicated input slice.

  Checked claims:
  * Every scratch memory has a response and every response carries
    the selected index and updated input stream.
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

variable {body : TxBody} {link : Word}

/-- The caller reaches the measured SHA entry and receives an admitted
reply computed from the same state and supplied scratch contents. -/
def InputWrite (s out : State) (j : Nat) (link : Word) (bytes data : List UInt8)
    (scratch : Memory) : Prop :=
  ∃ call, InputPort s call j link bytes data ∧
    WriterReceipt bytes data writerLink link scratch call out

/-- The measured writer returns to the exact link stored by the call. -/
theorem InputWrite.pc (h : InputWrite s out j link bytes data scratch) : out.pc = link := by
  obtain ⟨_, _, receipt⟩ := h
  exact receipt.pc

/-- A direct write leaves every protected field of the input loop intact. -/
theorem InputWrite.frame (h : InputWrite s out j link bytes data scratch) :
    InputFrame s.mem out.mem := by
  obtain ⟨_, port, receipt⟩ := h
  exact port.frame.trans receipt.inputFrame

/-- An actual response exists for every scratch memory. Every admitted
response extends the writer by this slice and resumes with the live cursor. -/
theorem InputCursor.respond (h : InputCursor body i coin hash signature j bytes s)
    (port : InputPort s call n link bytes data) (fits : bytes.length + data.length < 2 ^ 64)
    (scratch : Memory) :
    (∃ out, writerReply scratch call = some out) ∧
    ∀ out, writerReply scratch call = some out →
      WriterReceipt bytes data writerLink link scratch call out ∧
      InputCursor body i coin hash signature n (bytes ++ data) out := by
  obtain ⟨out, receipt⟩ := port.entry.extend port.prior port.argument fits scratch
  refine ⟨⟨out, receipt.reply⟩, ?_⟩
  intro other accepted
  obtain rfl := Option.some.inj (accepted.symm.trans receipt.reply)
  obtain ⟨a, b, c, d⟩ := port.regs
  obtain ⟨rbx, _, _, r13, r14, r15⟩ := receipt.kept
  exact ⟨receipt, h.after (port.frame.trans receipt.inputFrame)
    ⟨receipt.result.1, r15.trans a, r14.trans b, rbx.trans c, r13.trans d, receipt.thread⟩
    receipt.data⟩

/-- Each scratch choice gives a writer trace to the next actual local
continuation and preserves the measured prefix in that same state. -/
theorem InputCursor.write (h : InputCursor body i coin hash signature j bytes s)
    (port : InputPort s call n link bytes data) (fits : bytes.length + data.length < 2 ^ 64)
    (scratch : Memory) :
    ∃ out, InputWrite s out n link bytes data scratch ∧
      InputCursor body i coin hash signature n (bytes ++ data) out := by
  obtain ⟨⟨out, got⟩, all⟩ := h.respond port fits scratch
  obtain ⟨receipt, live⟩ := all out got
  exact ⟨out, ⟨call, port, receipt⟩, live⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
