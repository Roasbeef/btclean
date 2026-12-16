import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralState

/-!
  # The x86-64 P2PKH caller through the commitment read

  The expected commitment and computed digest may be equal or
  different. Their representations remain independent, with the
  computed digest on the stack and the expected bytes in the reader.

  Checked claims:
  * For arbitrary signature and key push encodings, the interpreter
    reads the selected commitment at the original locking object.
  * The retained slots, count and loader precede the fourth push.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original interpreter, hash calls and reader return preserve
the three existing slots and both pending opcodes at +533. -/
def ReadCommitment (hash signature key : List UInt8) (ptr address array fresh : Word)
    (call result ready : State) : Prop :=
  let items := hashItems ptr address fresh signature key
  (∃ ended loop, HashComplete hash signature key ptr address array fresh call result ended ∧
    AtCommitment hash signature key ptr address array fresh ended loop ∧
    LiteralReady hash array items loop ready) ∧
  array = headers 4 ∧ Earlier live items ∧ ready.pc = coreAMD64EvalScriptBase + 533 ∧
  Core.Output.Holds ready.mem (sp + 288#64) (reader 20) (reader 20 + 20) hash

/-- For each of the four independent scratch choices, the checked
GetScriptOp reads all twenty selected bytes and returns through
its original caller link with the computed digest still on the stack. -/
theorem readCommitment {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address fresh call result =>
        ∃ ready, ReadCommitment hash signature.data key.data ptr address array fresh
          call result ready) := by
  apply (reachCommitment seq pk size).extend
  intro array ptr address fresh last ctor back call ripemd done fin result fourth h _ _ _
  rintro ⟨ended, loop, hashState, entry⟩
  obtain ⟨slots, earlier⟩ := h.earlier seq size
  obtain ⟨ready, read⟩ := entry.read slots earlier size
  have state := read.state entry.path.frame entry.stack entry.path.active entry.rest size
  refine ⟨ready, ⟨ended, loop, hashState, entry, state⟩, slots, earlier, read.2.1.1, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, data⟩ := read.2.1
  simpa only [size, show word 20 = 20 from rfl] using data

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
