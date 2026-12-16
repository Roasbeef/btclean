import BtcLean.Impl.ISA.X86.VerifyUnlockEqualAt

/-!
  # The selected x86-64 comparison inputs

  The equality handler receives the independently computed hash
  and the commitment from the spent output in the same stack.

  Checked claims:
  * Every admitted unlocking pair reaches EvalScript +3342 for
    each of the four independent hash scratch choices.
  * The top operands have their exact twenty-byte bounds there.
    This boundary precedes their comparison.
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

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked loop enters OP_EQUALVERIFY after the same push.
The digest is in slot two and the commitment is in slot three. -/
def AtEqualVerify (hash signature key : List UInt8) (ptr address array fresh : Word)
    (call result target : State) : Prop :=
  let items := hashItems ptr address fresh signature key ++ [(payload 3, hash)]
  (∃ checked next entry, PushedCommitment hash signature key ptr address array fresh
    call result checked ∧ EqualLoop hash array items checked next ∧
    EqualAt hash array items next entry target) ∧
  target.pc = coreAMD64EvalScriptBase + 3342 ∧
  Core.Output.Holds target.mem (array + 48) fresh (fresh + 20) (Hash160.hash160 key) ∧
  Core.Output.Holds target.mem (array + 72) (payload 3) (payload 3 + 20) hash ∧
  DisjointRead fresh 20 (payload 3) 20

/-- The checked script with two unlocking pushes reaches the real
comparison handler with the selected bytes, independent digest and
exact operand bounds for every hash method scratch choice. -/
theorem reachEqualVerify {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address fresh call result =>
        ∃ target, AtEqualVerify hash signature.data key.data ptr address array fresh
          call result target) := by
  apply (pushCommitment seq pk size).extend
  intro array ptr address fresh last ctor back call ripemd done fin result fourth h _ _ _
  rintro ⟨checked, pushed⟩
  obtain ⟨_, _, _, _, _, _, _, _, step⟩ := id pushed
  obtain ⟨next, loop⟩ := step.advance size
  obtain ⟨entry, read⟩ := loop.read size
  obtain ⟨target, handler⟩ := (read.preserved loop size).dispatch size
  have contents := handler.stack.storage.1
  have digest : Core.Output.Holds target.mem (array + 48) fresh
      (fresh + word (Hash160.hash160 key.data).length) (Hash160.hash160 key.data) :=
    contents 2 (by simp [hashItems])
  have literal : Core.Output.Holds target.mem (array + 72) (payload 3)
      (payload 3 + word hash.length) hash := contents 3 (by simp [hashItems])
  rw [Hash160.hash160_length, show word 20 = 20 from rfl] at digest
  rw [size, show word 20 = 20 from rfl] at literal
  exact ⟨target, ⟨checked, next, entry, pushed, loop, handler⟩, handler.pc,
    digest, literal, (pushed.pair size).2.2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
