import BtcLean.Impl.ISA.X86.VerifySavedPairMethodKey

/-!
  # The virtual method on the original caller

  A matching commitment reaches both encoding checks. When
  DERSIG is enabled the signature body must be strict. The method
  prologue uses the two actual vectors and the installed checker.

  Checked claims:
  * Each qualifying comparison path reaches the key shape test.
  * The original verifier, reader and P2SH copy survive entry.
  * Both resulting branches have a concrete reached state.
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

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}


open BtcLean.Secp256k1
variable {origin target result signed checked call builder fin back : State}
variable {input : TxIn} {coin : Coin} {left right : Script.Token}

/-- Both encoding calls and the resulting dispatch belong to
the same execution, with the original verifier's retained data. -/
def MethodRoute [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature key : List UInt8) (ptr address : Word)
    (origin target u result entry : State) : Prop :=
  let array := Core.SequencePool.headers 4
  ∃ first signed, EncodingRequest flags hash signature key ptr address origin target u first ∧
    EncodingSuccess flags signature key ptr address array first signed result ∧
    AtMethod flags hash signature key ptr address array result entry ∧
    CheckCaller flags signature key origin entry.mem

/-- A signature body that satisfies the selected DER rule reaches
the original public key's length and tag test along every permitted
comparison path. No checker return is a premise. -/
theorem reachMethod (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
        ∃ result entry t,
          MethodRoute flags hash left.data right.data ptr address s target u result entry ∧
          KeyChecked hash left.data right.data ptr address (Core.SequencePool.headers 4)
            entry t := by
  intro supplied
  apply (reachEncoding m empty flags seq pk size same).extend
  intro ptr address s call result target invoked out u _ _ _ reached
  obtain ⟨z, first, request, src, path⟩ := reached
  have good : ¬(flags.derSig && !Der.isStrict left.data.dropLast) = true := by
    cases bit : flags.derSig
    · simp
    simp [strict bit]
  rw [ite_eq_right good] at path
  obtain ⟨signed, run, caller⟩ := path
  obtain ⟨_, _, _, _, _, _, push, ready⟩ := request.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, mask⟩ := push
  have limit := (seq.bounds left (by simp)).2
  obtain ⟨entry, gate⟩ := ready.enterMethod run src mask size limit
  have kept : CheckKeeps z.mem entry.mem :=
    fun a n _ gap => gate.call.reads a n (gap.storeField 3592 288 (by decide))
      (gap.storeField 3888 4 (by decide))
  obtain ⟨pos, bound⟩ := seq.bounds right (by simp)
  obtain ⟨t, check⟩ := gate.test size limit pos bound
  exact ⟨z, entry, t, ⟨first, signed, request, run, gate, caller.after kept⟩, check⟩

/-- The measured key test has a concrete execution at +91 or +122
with the original flag word retained at the virtual method entry. -/
theorem existsMethod (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ∃ ptr address s target u result entry t,
      MethodRoute flags hash left.data right.data ptr address s target u result entry ∧
      KeyChecked hash left.data right.data ptr address (Core.SequencePool.headers 4) entry t ∧
      entry.regs 13 = Eval.Consensus.argument flags ∧
      (Spend.HasKeyShape right.data → t.pc = coreAMD64CheckECDSASignatureBase + 122) ∧
      (¬ Spend.HasKeyShape right.data → t.pc = coreAMD64CheckECDSASignatureBase + 91) := by
  intro supplied
  obtain ⟨ptr, address, s, target, u, result, entry, t, route, key⟩ :=
    (reachMethod m empty flags seq pk size same strict).witness
  refine ⟨ptr, address, s, target, u, result, entry, t, route, key, ?_,
    fun good => (key.copy good).1, key.reject⟩
  obtain ⟨_, _, _, _, gate, _⟩ := route
  exact gate.kept.2.1

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
