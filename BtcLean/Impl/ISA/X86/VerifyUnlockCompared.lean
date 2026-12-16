import BtcLean.Impl.ISA.X86.VerifyUnlockCompareTest

/-!
  # The tested x86-64 comparison on a selected key and commitment

  The call state fixes both inputs before any result or scratch
  can be chosen. The only condition on the result is the signed
  C comparison on the actual memory ranges.

  Checked claims:
  * Every admitted two-push input reaches a well-formed comparison
    call under all four earlier hash scratch choices.
  * Every permitted reply reaches EvalScript +17771 with the correct
    equality bit, both stack bounds and OP_CHECKSIG still unread.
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


open Core.StackItems (prior)

variable {invoked : State} {ret : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For every legal two-push unlock and twenty-byte commitment,
the actual comparison entry satisfies its ABI and every permitted
reply reaches the linked equality decision with both inputs intact. -/
theorem compareCommitment {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address fresh call result =>
        ∃ target invoked, AtCompare hash signature.data key.data ptr address array fresh
          call result target invoked ∧ LibraryEntry invoked (coreAMD64EvalScriptBase + 18118) ∧
          ∀ ret, CompareReply invoked ret → ∀ scratch volatile,
            let back := compareReturn invoked ret scratch volatile
            CompareBack array ret target back ∧ ∃ out,
              Compared hash signature.data key.data ptr address array fresh target back out) := by
  apply (reachCompare seq pk size).extend
  intro array ptr address fresh last ctor back call ripemd done fin result fourth h _ _ _
  rintro ⟨target, invoked, compareAt⟩
  refine ⟨target, invoked, compareAt, compareAt.library, ?_⟩
  intro ret reply scratch volatile
  have returned := compareAt.returned ret scratch volatile
  exact ⟨returned, compareAt.test reply returned⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
