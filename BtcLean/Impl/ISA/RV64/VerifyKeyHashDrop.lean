import BtcLean.Impl.ISA.RV64.VerifyKeyHashPop

/-!
  # The RV64 hash caller retires the copied key

  The heap witness separates the last key from the two
  original payloads. The delete service receives exactly
  the allocation just removed from the stack.

  Checked claims:
  * The size matches the copied key's capacity.
  * The linked call returns to the next interpreter instruction.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (imageIndex readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.StackItems (prior)
open VerifySequencePool (respond atDelete)

/-- The path from the last hash response through the sized-delete
request and the concrete return to EvalScript. -/
def Dropped (array fresh : Word) (length : Nat) (out back : State) : Prop :=
  ∃ call, CheckedTrace permissions out call ∧ call.pc = coreRV64SizedDeleteBase ∧
    Text.Mapped call.pc coreRV64SizedDelete call.mem ∧
    TextAccess permissions call.pc coreRV64SizedDelete.size ∧
    call.regs 1 = coreRV64EvalScriptBase + 1850 ∧ call.regs 2 = child sp ∧
    (child sp).toNat % 16 = 0 ∧ call.regs 10 = fresh ∧ fresh ≠ 0 ∧
    call.regs 11 = word length ∧ call.mem = popped out.mem array ∧
    respond call = some back ∧ back.pc = coreRV64EvalScriptBase + 1850 ∧
    LoopRegs out.regs back.regs ∧ back.mem = popped out.mem array

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The caller uses the checked end pointer, the owned third slot
and the linked delete entry to release the duplicate with its
original capacity and retain the caller's loop registers. -/
theorem Hashed.dropFrom (done : Hashed signature key ptr address array fresh out)
    (handler : HandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) : ∃ back, Dropped array fresh key.length out back := by
  obtain ⟨pc, top, _, _, image, ex, r, dst, stack⟩ := done
  obtain ⟨contents, owned, slots⟩ := stack.contents
  have head := stack.header
  rw [dst] at head
  have third := contents.tail.tail.head
  rw [BitVec.add_assoc, show (24 : Word) + 24 = 48 from rfl] at third
  have nz := (owned.fresh (ptr := fresh) (bytes := key) (by simp)).1.1
  have aligned : array.toNat % 8 = 0 := by have := slots.2.2.1; omega
  have gap : DisjointRead (sp + 64) 8 array 96 :=
    (slots.apart (prior _ (kept (by decide)))).flip
  obtain ⟨call, path, target, link, arg, length, same, effect⟩ :=
    popCall image ex handler.stack head slots.1.2.1 aligned gap third nz
  rw [← pc] at path
  obtain ⟨loaded, access⟩ :=
    handler.code size .delete (imageIndex coreRV64SizedDeleteBase) rfl (by decide +kernel)
  refine ⟨⟨call.regs 1, call.regs, call.mem⟩, call, path, target, ?_, ?_, link,
    (same 2 (by decide)).trans top, by decide, arg, nz, length, effect, atDelete target,
    link, same, effect⟩
  · rw [target]; exact path.mapped loaded access.2
  rw [target]
  exact access

/-- The original caller releases the copied key after computing the digest. -/
theorem Hashed.drop (done : Hashed signature key ptr address array fresh out)
    (handler : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) : ∃ back, Dropped array fresh key.length out back :=
  done.dropFrom handler.history size

/-- Each choice of the four scratch areas reaches the same pop
and a checked release of the copied key with its exact size. -/
theorem dropCopy {input : TxIn} {coin : Coin} {signature key : Script.Token}
    {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun _ _ array fresh _ out => ∃ back, Dropped array fresh key.data.length out back) := by
  apply (hashReturned seq pk size).continueWith
  intro _ _ _ _ _ _ done handler _
  exact done.drop handler size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
