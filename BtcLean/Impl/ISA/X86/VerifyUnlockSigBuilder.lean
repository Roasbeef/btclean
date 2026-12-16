import BtcLean.Impl.ISA.X86.VerifyUnlockSigBuilt

/-!
  # The x86-64 P2PKH call that builds the signature script

  With a matching public key the selected P2PKH script is copied
  inline before the signature is added to an empty CScript. The call
  reaches the linked builder. The checker object is not yet read.

  Checked claims:
  * Every permitted service continuation reaches the nested call.
  * A builder entry exists without an external-response hypothesis.
  * Both live vector arguments still contain the unlocking bytes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

variable {s : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The builder receives the same readable signature allocation.
The public key remains separately owned and readable as well. -/
theorem AtSignatureBuilder.operands
    (h : AtSignatureBuilder hash signature key array ptr address v u entry s t) :
    UserSpan permissions.readable (t.regs 6) 24 ∧
      Core.Output.Holds t.mem (t.regs 6) ptr (ptr + word signature.length) signature ∧
      UserSpan permissions.readable (array + 24) 24 ∧
      Core.Output.Holds t.mem (array + 24) address (address + word key.length) key ∧
      UserSpan permissions.readable ptr signature.length ∧
      UserSpan permissions.readable address key.length ∧
      DisjointRead ptr signature.length address key.length := by
  have contents := h.stack.storage.1
  obtain ⟨first, second, _, _, sig, pub, gap⟩ := h.start.toAtSigCall.operands
  rw [h.start.vectors.1] at first
  rw [h.start.vectors.2] at second
  rw [h.arg]
  refine ⟨first, ?_, second, contents 1 (by simp), sig, pub, gap⟩
  simpa [word] using contents 0 (by simp)

/-- For each permitted hash and comparison reply the legacy helper
copies the 25 actual locking bytes and calls the linked CScript
signature builder with the original signature vector. -/
theorem reachSignatureBuilder {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry s t,
        AtSignatureBuilder hash signature.data key.data array ptr address target u entry s t) := by
  apply (reachBoundSigCall seq pk size same).extend
  intro array ptr address fresh call result target invoked out u site released
  rintro ⟨entry, s, h⟩
  exact ⟨entry, s, h.builder size⟩

/-- A builder entry exists for each matching pair of unlocking pushes.
No checker implementation or signature verdict is assumed. -/
theorem existsSignatureBuilder {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u entry s t,
      AtSignatureBuilder hash signature.data key.data array ptr address target u entry s t := by
  obtain ⟨array, ptr, address, _, target, u, call⟩ :=
    (reachSignatureBuilder seq pk size same).witness
  exact ⟨array, ptr, address, target, u, call⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
