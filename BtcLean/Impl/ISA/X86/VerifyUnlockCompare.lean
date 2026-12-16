import BtcLean.Impl.ISA.X86.VerifyUnlockEqualBytes

/-!
  # Both locking-script arguments at the x86-64 comparison service

  The two input registers carry the digest and commitment directly.
  At this boundary the external comparison has yet to run.

  Checked claims:
  * The real call and transfer stub supply the same two byte ranges
    after every combination of hash scratch contents.
  * At least one comparison result exists. Every permitted result
    tests zero in the low 32 bits exactly when the two digests agree.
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

/-- The import request carries readable arguments from this same
interpreter run and determines the zero test for any comparison reply. -/
structure AtCompare (hash signature key : List UInt8) (ptr address array fresh : Word)
    (call result target invoked : State) : Prop where
  /-- The locking script reached the four-item comparison handler. -/
  prior : AtEqualVerify hash signature key ptr address array fresh call result target
  /-- Both linked caller and import transfer executed. -/
  request : CompareCall array fresh target invoked
  /-- The left operand is the digest of the selected public key. -/
  left : CompareInput invoked.mem (invoked.regs 7) (Hash160.hash160 key)
  /-- The right operand is the literal commitment. -/
  right : CompareInput invoked.mem (invoked.regs 6) hash
  /-- An external result is possible on the actual inputs. -/
  possible : ∃ ret, CompareReply invoked ret
  /-- Equality of the independent digest and commitment decides the low-word test. -/
  zero : ∀ ret, CompareReply invoked ret → (ret.truncate 32 = 0 ↔ Hash160.hash160 key = hash)

/-- Every admissible two-push unlock reaches the resolved comparison
with both original inputs for all four preceding hash scratch choices. -/
theorem reachCompare {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address fresh call result =>
        ∃ target invoked, AtCompare hash signature.data key.data ptr address array fresh
          call result target invoked) := by
  apply (reachEqualVerify seq pk size).extend
  intro array ptr address fresh last ctor back call ripemd done fin result fourth h _ _ _
  rintro ⟨target, prior⟩
  obtain ⟨invoked, request⟩ := prior.request size
  obtain ⟨left, right⟩ := prior.operands size request
  exact ⟨target, invoked, prior, request, left, right, Core.Memcmp.Response.possible _ _ _ _,
    fun _ reply => reply.zero size request left right⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
