import BtcLean.Impl.ISA.X86.VerifyUnlockSigCompleted

/-!
  # The complete canonical signature header at payload setup

  The input may have used a non-minimal unlocking push. The executed
  builder instead selects its header using the signature's actual
  byte count, including the final hash-type byte.

  Checked claims:
  * Each matching pair reaches +90 with exactly the direct header.
  * The two input vectors and locking program survive on that path.
  * The service choices admit a concrete run for each input.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The common site starts with the exact direct count and contiguous
bytes of the independently encoded header and both original vectors. -/
theorem SignatureHeader.payload
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (bound : signature.length ≤ 520) :
    let bytes := Spend.signatureHeader signature
    y.pc = coreAMD64BuildSignatureScriptBase + 90 ∧
      readLE y.mem (pushObject + 28) 4 = word bytes.length ∧
      Core.Storage y.mem pushObject pushObject bytes.length ∧
      Core.ScriptRange y.mem pushObject (pushObject + word bytes.length) bytes ∧
      Core.Output.Holds y.mem array ptr (ptr + word signature.length) signature ∧
      Core.Output.Holds y.mem (array + 24) address (address + word key.length) key := by
  have fit : (Spend.signatureHeader signature).length ≤ 28 := by
    rw [Spend.signatureHeader_length bound]
    split_ifs <;> decide
  obtain ⟨count, view⟩ := h.ready.header
  exact ⟨h.ready.pc, count, .inl ⟨count, fit, rfl⟩, view,
    by simpa [word] using h.stack.storage.1 0 (by simp), h.stack.storage.1 1 (by simp)⟩

/-- Every matched signature and public key reach payload setup with
the complete signature header under every preceding reply choice. -/
theorem reachSignatureHeader {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry s t z out y,
        SignatureHeader hash signature.data key.data array ptr address target u
          entry s t z out y) := by
  apply (reachSignatureMarker seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨entry, s, t, z, out, h⟩
  exact ⟨entry, s, t, z, out, h.complete size (seq.bounds signature (by simp)).2⟩

/-- Each matching input has a concrete checked path to the completed
header, without assuming a signature result or a builder response. -/
theorem existsSignatureHeader {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u entry s t z out y,
      SignatureHeader hash signature.data key.data array ptr address target u
        entry s t z out y := by
  obtain ⟨array, ptr, address, _, target, u, call⟩ :=
    (reachSignatureHeader seq pk size same).witness
  exact ⟨array, ptr, address, target, u, call⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
