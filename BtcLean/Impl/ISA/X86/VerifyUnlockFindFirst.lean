import BtcLean.Impl.ISA.X86.VerifyUnlockFindInterval

/-!
  # The first retained fragment in FindAndDelete

  At the first iteration the two input pointers coincide.
  The call still uses the linked memmove stub. Its zero-count
  return is followed by the empty-copy branch at +221.

  Checked claims:
  * Every admitted response on the matching spend reaches +265.
  * The first copy and initial pattern test have one concrete witness.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The first iteration leaves both input cursors at offset zero
and the temporary script empty. -/
theorem AtFindLoop.start
    (h : AtFindLoop hash signature key ptr address array buffer v u last s)
    (size : hash.length = 20) :
    ∃ t, FindCopied scriptCode 0 0 s t ∧
      FindTest hash signature buffer last.regs scriptCode [] 0 t := by
  have loop : FindLoop hash signature buffer last.regs (lockAt 0) (lockAt (0 + 0)) [] 0 s :=
    h.2.2.2
  obtain ⟨t, path, test⟩ := loop.interval (i := 0) (n := 0) size (by decide) (by decide)
  exact ⟨t, path, test⟩

/-- The same checked scan and service path reaches the first pattern
test for any matching two-push spend. -/
theorem reachFindTest {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ data last s t,
        AtFindLoop hash signature.data key.data ptr address array data target u last s ∧
        FindCopied scriptCode 0 0 s t ∧
        FindTest hash signature.data data last.regs scriptCode [] 0 t) := by
  apply (reachFindLoop seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨data, last, s, h⟩
  obtain ⟨t, path, test⟩ := h.start size
  exact ⟨data, last, s, t, h, path, test⟩

/-- A concrete choice of all earlier replies also reaches the first
pattern test, including the linked empty-copy call. -/
theorem existsFindTest {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u data last s t,
      AtFindLoop hash signature.data key.data ptr address array data target u last s ∧
      FindCopied scriptCode 0 0 s t ∧
      FindTest hash signature.data data last.regs scriptCode [] 0 t := by
  obtain ⟨array, ptr, address, _, target, u, path⟩ := (reachFindTest seq pk size same).witness
  exact ⟨array, ptr, address, target, u, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
