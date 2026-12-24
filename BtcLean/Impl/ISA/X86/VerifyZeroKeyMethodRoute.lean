import BtcLean.Impl.ISA.X86.VerifyItemMethodKey
import BtcLean.Impl.ISA.X86.VerifyItemMethodCall
import BtcLean.Impl.ISA.X86.VerifyItemMethodRejected
import BtcLean.Impl.ISA.X86.VerifyItemMethodOutput
import BtcLean.Impl.ISA.X86.VerifyZeroKeyEncodingRoute

/-!
  # The virtual signature checker with an empty key

  A permitted signature encoding continues to the same virtual call
  as an ordinary key. The second argument is the null key slot.

  Checked claims:
  * Every permitted signature reaches the installed checker method.
  * Equal key pointers select its false block.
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

/-- Both encoding calls and the resulting dispatch belong to
the same execution, with the original verifier's retained data. -/
def ZeroKeyMethodRoute [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature : List UInt8) (origin target u result entry : State) : Prop :=
  let array := Core.SequencePool.headers 4
  ∃ first signed, ZeroKeyEncodingRequest flags hash signature origin target u first ∧
    ItemEncodingSuccess flags signature [] (signatureSlot signature) 0 array first signed result ∧
    ItemAtMethod flags hash signature [] (signatureSlot signature) 0 array result entry ∧
    ZeroKeyCheckCaller flags signature origin entry.mem

/-- A permitted signature encoding reaches the checker's false block along
every permitted comparison path, since the key vector is empty. No checker
return is a premise. -/
theorem reachZeroKeyMethod (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val token op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 [] = hash)
    (permitted : Script.Interpreter.checkSignatureEncoding flags token.data = .ok ()) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ZeroKeyThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash token.data fun s target u =>
        ∃ result entry t,
          ZeroKeyMethodRoute flags hash token.data s target u result entry ∧
          ItemKeyMissing hash token.data (signatureSlot token.data) 0
            (Core.SequencePool.headers 4) entry t := by
  intro supplied
  apply (reachZeroKeyEncoding m empty flags seq pk size same).extend
  intro s call result target invoked out u _ _ _ reached
  obtain ⟨z, first, request, src, path⟩ := reached
  have good : Script.Interpreter.checkSignatureEncoding flags token.data ≠
      .error .sigDer := by
    rw [permitted]
    exact nofun
  rw [ite_eq_right good] at path
  obtain ⟨signed, run, caller⟩ := path
  obtain ⟨_, _, _, _, _, _, push, ready⟩ := request.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, mask⟩ := push
  obtain ⟨_, _, _, _, _, limit, _⟩ := seq
  obtain ⟨entry, gate⟩ := ready.enterMethod run src mask size limit
  have kept : CheckKeeps z.mem entry.mem :=
    fun a n _ gap => gate.call.reads a n (gap.storeField 3592 288 (by decide))
      (gap.storeField 3888 4 (by decide))
  obtain ⟨t, check⟩ := gate.missing size limit
  exact ⟨z, entry, t, ⟨first, signed, request, run, gate, caller.after kept⟩, check⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
