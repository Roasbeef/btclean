import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingReady

/-!
  # Encoding checks after signature deletion

  The verified comparison and hash responses select one and the
  same caller through signature construction, deletion and release.
  At this boundary the encoding tests have yet to execute.

  Checked claims:
  * Every admitted response chain reaches the common +648 entry.
  * A concrete response chain witnesses the same result.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For the supplied unlocking pair and matching spent output, each
admitted earlier reply reaches the encoding checks with the independent
deletion result, freeing the long signature temporary exactly once. -/
theorem reachEncoding {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ data last s t done out first,
        AtEncoding hash signature.data key.data ptr address array data target u
          last s t done out first) := by
  apply (reachFindReturn seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨data, last, s, t, done, out, returned⟩
  exact ⟨data, last, s, t, done, out, returned.ready size (seq.bounds signature (by simp)).2⟩

/-- The same two pushes admit a response witness through the
measured release and the deletion-count test. -/
theorem existsEncoding {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u data last s t done out first,
      AtEncoding hash signature.data key.data ptr address array data target u
        last s t done out first := by
  obtain ⟨array, ptr, address, _, target, u, path⟩ := (reachEncoding seq pk size same).witness
  exact ⟨array, ptr, address, target, u, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
