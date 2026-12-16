import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerHash

/-!
  # A matching P2PKH key reaches x86-64 SignatureHash

  The selected comparison response retains the original vector
  slots. Applying the checked allocation and both transfer cases
  to each such response gives the complete path to the hash call.

  Checked claims:
  * Every admitted sequence of prior replies reaches SignatureHash.
  * The original key and the full hash type reach their ABI arguments.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Keeping the checker entry explicit identifies the saved registers
that this same invocation must restore after it releases the copy. -/
def CopiedHashCall (hash signature key : List UInt8) (ptr address array : Word)
    (method : UInt8) (v u entry t : State) : Prop :=
  ∃ z request alloc setup s,
    CopiedKey hash signature key ptr address array v u entry z ∧
    SignatureAllocated hash signature key ptr address array z request alloc ∧
    SignatureSetup hash signature key ptr address array z alloc setup ∧
    SignatureTransfer signature key ptr address array setup s ∧
    CalledHash hash signature key ptr address array method z s t

/-- Each stage starts at the exact state reached by the previous
one, from the virtual checker call through the hash function entry. -/
structure SignatureHashPath (hash signature key : List UInt8) (ptr address array : Word)
    (method : UInt8) (v u t : State) : Prop where
  /-- The method byte is the final signature byte. -/
  last : signature.getLast? = some method
  /-- The allocation and transfer belong to the same checker invocation. -/
  path : ∃ entry, CopiedHashCall hash signature key ptr address array method v u entry t
  /-- The local key pointer still names the second unlocking push. -/
  localKey : ∀ i, ∀ hi : i < key.length, t.mem (t.regs 15 + word i) = key[i].toBitVec

/-- The copied key and the freshly shortened signature reach their
common hash call, preserving the exact method and key bytes. -/
theorem CopiedKey.hashPath (h : CopiedKey hash signature key ptr address array v u entry z)
    (early : Earlier live [(ptr, signature), (address, key)]) (slots : array = headers 4)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (shape : Spend.HasKeyShape key) :
    ∃ method t, SignatureHashPath hash signature key ptr address array method v u t := by
  have pos : 0 < signature.length := h.memory.stack.storage.2.1.1
  have last : signature.length - 1 < signature.length := by omega
  have actual : signature.getLast? = some signature[signature.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem last]
  obtain ⟨req, alloc, fresh⟩ := h.allocate early slots size bound
  obtain ⟨setup, ready⟩ := fresh.prepare size bound
  obtain ⟨s, copied⟩ := ready.copy size bound
  obtain ⟨t, call⟩ := copied.callHash ready size bound actual
  refine ⟨_, t, actual, ⟨entry, z, req, alloc, setup, s, h, fresh, ready, copied, call⟩, ?_⟩
  have fit : key.length ≤ 65 := by
    rcases key with _ | ⟨tag, rest⟩
    · exact Nat.zero_le _
    obtain ⟨_, count, length, choices⟩ := keyLayout shape
    omega
  intro i hi
  rw [call.args.2.1, call.localKey i (hi.trans_le fit), h.bytes i hi]

/-- Every previous response sequence for a matching key of the
required shape reaches SignatureHash with both copied operands. -/
theorem reachSignatureHash {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (good : Spend.HasKeyShape key.data) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ method t,
        SignatureHashPath hash signature.data key.data ptr address array method target u t) := by
  apply (reachCopiedKey seq pk size same good).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨entry, z, copied⟩
  obtain ⟨_, _, _, pushed, _, _⟩ := site.prior.1
  exact copied.hashPath released.earlier pushed.1 size (seq.bounds signature (by simp)).2 good

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
