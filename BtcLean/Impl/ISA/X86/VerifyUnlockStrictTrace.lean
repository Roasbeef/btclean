import BtcLean.Impl.ISA.X86.VerifyUnlockStrictInvoke

/-!
  # The x86-64 parser path for all strict integer encodings

  Width failures and scalar failures have different compact calls.
  The input signature remains the byte vector at verifier entry.
  Each requested service admits a response.

  Checked claims:
  * Every admitted key and initializer reply yields the measured
    integer decision and the checked final compact return.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {i x z : Nat} {deep : Bool}
  {y k b e w q s t u out : State} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {coin : Coin} {ptr address array : Word} {method : UInt8}
  {v first entry choice : State} {epilogue : Option State}
  {response : State}

/-- This parser path includes each key, initializer and compact reply
at the request where it is made, with a witness for each service. -/
def StrictChecked (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (y k : State) : Prop :=
  AtPublicParser key y k ∧ (∃ b, PublicReply encode k b) ∧
    ∀ b, PublicReply encode k b → ∃ e w, AtDerEntry signature y b e ∧ AtCompact e w ∧
      (∃ q, CompactReply w q) ∧ ∀ q, CompactReply w q →
        CompactResult sig (ShaReply.argument w.mem (w.regs 2) 64) 1
          (ShaReply.argument q.mem (w.regs 6) 64) ∧
        KeyResult encode key 1 (ShaReply.argument b.mem verifySP 64) ∧
        ∃ t, StrictChoice left right b e q t ∧
          StrictPlan sig left right b e t (StrictLast sig left right y b e)

/-- Once the public key parses, every strict DER item reaches the
parser return with its measured values or the cleared pair. -/
theorem LegacyHashReturn.parseFields
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v first entry choice y epilogue)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (shape : Spend.HasKeyShape key) (parsed : Spend.keyParses key = true)
    (pair : StrictFields signature.dropLast left right x z)
    (rep : Faithful encode sig) :
    ∃ k, StrictChecked encode sig signature key left right y k := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨k, call⟩ := h.publicParser size shape
  refine ⟨k, call, call.request.reply encode, ?_⟩
  intro b pub
  obtain ⟨e, entry⟩ := h.enterDer size bound parsed call pub
  obtain ⟨w, init⟩ := entry.compact h.memory.source size
  refine ⟨e, w, entry, init, init.request.reply, ?_⟩
  intro q cleared
  obtain ⟨t, choice⟩ := init.strictChoice entry h.memory.source size pair cleared
  exact ⟨init.request.initial rep cleared, call.keyObject parsed pub, t, choice,
    choice.invoke entry h.memory.source size pair sig⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
