import BtcLean.Impl.ISA.X86.VerifySavedPairMethodTransfer
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerHash

/-!
  # The flagged checker reaches the linked SignatureHash call

  The checker uses two copies. It puts the public key on its stack
  and the signature in a new vector. Both the one-byte and bulk paths
  keep the original caller while the checker removes the hash type.

  Checked claims:
  * The selected DER rule and key shape lead to the actual hash call.
  * The final signature byte supplies the method and R15 names the copied key.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word}
  {flags : Script.Flags} {origin target result entry u t : State}

open BtcLean.Secp256k1

/-- Both admitted key shapes fit in the checker's 65-byte array. -/
theorem methodKeyFits (good : Spend.HasKeyShape key) : key.length ≤ 65 := by
  rcases key with _ | ⟨tag, rest⟩
  · exact Nat.zero_le _
  obtain ⟨_, count, length, choices⟩ := keyLayout good
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A single invocation reaches SignatureHash with the key and method
byte from the same two unlocking pushes. -/
structure MethodHash (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address : Word) (method : UInt8) (origin target u t : State) : Prop where
  /-- The hash type is the final byte of the original signature. -/
  last : signature.getLast? = some method
  /-- Each call starts from the preceding return on this flagged path. -/
  path : let array := Core.SequencePool.headers 4
    ∃ result entry z request alloc setup s,
      MethodRoute flags hash signature key ptr address origin target u result entry ∧
      MethodCopy hash signature key ptr address array entry z ∧
      SignatureAllocated hash signature key ptr address array z request alloc ∧
      SignatureSetup hash signature key ptr address array z alloc setup ∧
      SignatureTransfer signature key ptr address array setup s ∧
      CheckKeeps setup.mem s.mem ∧
      CalledHash hash signature key ptr address array method z s t
  /-- R15 points to the copied key bytes at hash entry. -/
  localKey : ∀ i, ∀ hi : i < key.length, t.mem (t.regs 15 + word i) = key[i].toBitVec

/-- A matching shape on this flagged invocation reaches the linked
hash call after copying the key and shortening the signature. -/
theorem MethodRoute.callHash
    (path : MethodRoute flags hash signature key ptr address origin target u result entry)
    (tested : KeyChecked hash signature key ptr address (Core.SequencePool.headers 4) entry t)
    (early : Earlier live [(ptr, signature), (address, key)])
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (good : Spend.HasKeyShape key) :
    ∃ method finish, MethodHash flags hash signature key ptr address method origin target u
      finish := by
  have original := path
  obtain ⟨_, _, _, _, gate, _⟩ := path
  obtain ⟨z, localCopy⟩ := gate.copyPublicKey tested size bound good
  have pos : 0 < signature.length := localCopy.memory.stack.storage.2.1.1
  have last : signature.length - 1 < signature.length := by omega
  have actual : signature.getLast? = some signature[signature.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem last]
  obtain ⟨req, alloc, fresh⟩ := localCopy.allocate early rfl size bound
  obtain ⟨setup, ready⟩ := fresh.prepare size bound
  obtain ⟨s, copied, kept⟩ := copyMethodSignature ready size bound
  obtain ⟨finish, call⟩ := copied.callHash ready size bound actual
  refine ⟨_, finish, actual, ⟨result, entry, z, req, alloc, setup, s,
    original, localCopy, fresh, ready, copied, kept, call⟩, ?_⟩
  intro i hi
  rw [call.args.2.1, call.localKey i (hi.trans_le (methodKeyFits good)), localCopy.bytes i hi]

omit supplied in
/-- Every admitted comparison on the matching key reaches SignatureHash
when the signature satisfies the selected DER rule and the key has
a supported shape. -/
theorem reachMethodHash (m : Memory) (empty : Bool) (flags : Script.Flags)
    {input : TxIn} {coin : Coin} {left right : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
        ∃ method t, MethodHash flags hash left.data right.data ptr address method s target u t := by
  intro supplied
  apply (reachMethod m empty flags seq pk size same strict).extend
  intro ptr address s call result target invoked out u _ released _ reached
  obtain ⟨z, entry, t, path, tested⟩ := reached
  exact path.callHash tested released.earlier size (seq.bounds left (by simp)).2 good

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
