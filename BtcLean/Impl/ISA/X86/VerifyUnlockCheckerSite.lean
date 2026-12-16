import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerImage

/-!
  # The checker projection at the encoding return

  The original response choices still quantify over the linked
  hash and comparison calls. At +685, the actual pointer in the
  saved argument names an object whose first word addresses both
  method slots. The remainder of that object is unspecified.

  Checked claims:
  * The encoding returns retain the initialized checker projection.
  * The matching input pair reaches the projection without an
    assumption on the checker or any validation result.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original loaded text, checker object pointer and two
method addresses survive both encoding returns. -/
theorem CheckedEncodings.checker
    (h : CheckedEncodings hash signature key array ptr address v u result)
    (size : hash.length = 20) : Source hash result.mem ∧ CheckerImage result.mem := by
  obtain ⟨_, _, _, _, checks⟩ := h.1
  obtain ⟨_, _, _, prior⟩ := checks.prior
  have src := checks.reads.source prior.returned.source
  exact ⟨src, src.checker size⟩

/-- Every prior response chain for the supplied unlocking pair and
matching key hash reaches the encoding return with the actual checker
address point and method words. -/
theorem reachCheckerImage {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ state,
        CheckedEncodings hash signature.data key.data array ptr address target u state ∧
        Source hash state.mem ∧ CheckerImage state.mem) := by
  apply (reachCheckedEncodings seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨state, checks⟩
  exact ⟨state, checks, checks.checker size⟩

/-- A concrete response chain reaches the two installed checker
slots on this input pair. -/
theorem existsCheckerImage {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u state,
      CheckedEncodings hash signature.data key.data array ptr address target u state ∧
      Source hash state.mem ∧ CheckerImage state.mem := by
  obtain ⟨array, ptr, address, _, target, u, path⟩ := (reachCheckerImage seq pk size same).witness
  exact ⟨array, ptr, address, target, u, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
