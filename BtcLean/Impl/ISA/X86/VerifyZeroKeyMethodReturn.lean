import BtcLean.Impl.ISA.X86.VerifyItemMethodRejected
import BtcLean.Impl.ISA.X86.VerifyItemMethodCall
import BtcLean.Impl.ISA.X86.VerifyItemMethodKey
import BtcLean.Impl.ISA.X86.VerifyItemMethodOutput
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodRejected
import BtcLean.Impl.ISA.X86.VerifyZeroKeyMethodRoute

/-!
  # The signature checker returns false for an empty key

  The checker runs its prologue, the pointer comparison and the false
  epilogue. It copies neither operand.

  Checked claims:
  * Every permitted signature receives the same false return.
  * The flag word and the original caller survive the call.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature : List UInt8} {array : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}


open BtcLean.Secp256k1
variable {origin target result signed checked call builder fin back : State}
variable {input : TxIn} {coin : Coin} {left token : Script.Token}

/-- The checker restores the original flag word and preserves
the original verifier and any saved pair. -/
theorem ItemMethodRejected.caller [Core.CallerMemory (BitVec 64)]
    (h : ItemMethodRejected hash signature (signatureSlot signature) 0 array entry back)
    (start : ItemAtMethod flags hash signature [] (signatureSlot signature) 0 array result entry)
    (held : ZeroKeyCheckCaller flags signature origin entry.mem) :
    back.regs 13 = Eval.Consensus.argument flags ∧
      ZeroKeyCheckCaller flags signature origin back.mem := by
  rw [h.mem]
  exact ⟨(h.kept 13 (by decide)).trans start.kept.2.1, held.after (methodSavesKept entry)⟩

/-- The flagged invocation returns from the reached checker with false, no
copied inputs and the original caller intact. -/
def ZeroKeyBadMethod [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature : List UInt8) (s target u entry back : State) : Prop :=
  ∃ result, ZeroKeyMethodRoute flags hash signature s target u result entry ∧
    ItemMethodRejected hash signature (signatureSlot signature) 0 (Core.SequencePool.headers 4)
        entry back ∧
    back.regs 13 = Eval.Consensus.argument flags ∧ ZeroKeyCheckCaller flags signature s back.mem

/-- When the signature encoding is permitted and the commitment matches, the
empty key induces a false checker return along each admitted comparison
path. -/
theorem rejectZeroKeyMethod (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val token op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 [] = hash)
    (permitted : Script.Interpreter.checkSignatureEncoding flags token.data = .ok ()) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ZeroKeyThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash token.data fun s target u =>
        ∃ entry back,
          ZeroKeyBadMethod flags hash token.data s target u entry back := by
  intro supplied
  apply (reachZeroKeyMethod m empty flags seq pk size same permitted).extend
  intro s call result target invoked out u _ _ _ reached
  obtain ⟨z, entry, t, route, key⟩ := reached
  have keep := route
  obtain ⟨_, _, _, _, gate, caller⟩ := route
  obtain ⟨back, failed⟩ := gate.reject key size
  exact ⟨entry, back, z, keep, failed, failed.caller gate caller⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
