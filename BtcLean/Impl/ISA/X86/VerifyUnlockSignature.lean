import BtcLean.Impl.ISA.X86.VerifyUnlockSigCall

/-!
  # A matching key reaches the linked x86-64 EvalChecksig

  The successful comparison and the two checked interpreter iterations
  precede the call. The committed key remains a separate allocation
  from the signature at the actual argument addresses.

  Checked claims:
  * Every admitted comparison reply on a matching key reaches the call.
  * RDI and RSI select readable headers and the two original payloads.
  * This result stops at entry. It assumes no signature verdict.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At the helper entry both actual argument vectors and their
represented bytes are readable, and their payloads are separate. -/
theorem AtSigCall.operands (h : AtSigCall hash signature key array ptr address v u entry t) :
    UserSpan permissions.readable (t.regs 7) 24 ∧
      UserSpan permissions.readable (t.regs 6) 24 ∧
      Core.Output.Holds t.mem (t.regs 7) ptr (ptr + word signature.length) signature ∧
      Core.Output.Holds t.mem (t.regs 6) address (address + word key.length) key ∧
      UserSpan permissions.readable ptr signature.length ∧
      UserSpan permissions.readable address key.length ∧
      DisjointRead ptr signature.length address key.length := by
  obtain ⟨contents, owned, slots⟩ := h.stack.storage
  have sig := owned.head.2
  have pub := owned.tail.head.2
  rw [h.vectors.1, h.vectors.2]
  refine ⟨?_, slots.1.2.1.field 24 24 (by decide), ?_, contents 1 (by simp), sig.1.2.1,
    pub.1.2.1, sig.apart (owned.tail.span (by simp))⟩
  · simpa [UserSpan] using slots.1.2.1.field 0 24 (by decide)
  simpa [word] using contents 0 (by simp)

/-- A matching public-key hash reaches the actual EvalChecksig call
with the same two unlocking items for every allowed service response.
The transaction checker is represented only by the observed pointer. -/
theorem reachSigCall {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry t,
        AtSigCall hash signature.data key.data array ptr address target u entry t) := by
  apply (reachCheckSig seq pk size same).extend
  intro array ptr address fresh call result target invoked out u site released
  rintro ⟨entry, h⟩
  exact ⟨entry, h.invoke size⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
