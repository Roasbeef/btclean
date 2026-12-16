import BtcLean.Impl.ISA.RV64.VerifyKeyHashThird

/-!
  # The RV64 P2PKH stack after OP_HASH160

  Core has released both the copied key and the local vector.
  The replacement allocation now belongs to the interpreter stack.

  Checked claims:
  * The first two slots still contain the original signature and key.
  * The third slot holds HASH160 of that key and the fourth is vacant.
  * The checked path resumes at the stack-depth test.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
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

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)
open Core.StackItems (withItems withRegion restrictFresh Contents)

/-- The digest occupies the third slot, the signature and key
are unchanged and the entire array is still owned by the caller. -/
theorem Copied.append (run : Copied ptr address array fresh signature key out u)
    (back : Released u t) (done : Hashed signature key ptr address array fresh out) :
    Eval.Payload.Appended permissions live t.mem array 4
      [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)] := by
  obtain ⟨rfl, _, _⟩ := run.kept
  obtain ⟨holds, own, slots⟩ := run.earlier back done
  have item := run.third back
  obtain ⟨_, _, alloc, _⟩ := run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space, _⟩ := alloc
  let items := [(ptr, signature), (address, key)]
  have sized : Core.Heap.Fresh (withRegion (withItems live items) (headers 4) 96)
      permissions.readable permissions.writable 0 0 (payload 2) (Hash160.hash160 key).length := by
    rw [Hash160.hash160_length]
    exact restrictFresh space fun x h => h.imp_left (Core.StackItems.mono (fun _ hh => .inl hh))
  refine ⟨holds.append (Core.StackItems.headersOfReads fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) ?_, own.appendWithArray (by rw [Hash160.hash160_length]; decide)
    slots sized⟩
  rw [Hash160.hash160_length]
  exact item

/-- The checked return from HASH160 includes the linked copy,
the local deallocation and the complete stack at the depth test. -/
def Stacked (ptr address array fresh : Word) (signature key : List UInt8)
    (out t : State) : Prop :=
  (∃ u, Copied ptr address array fresh signature key out u ∧ Released u t) ∧
  t.pc = coreRV64EvalScriptBase + 460 ∧ LoopRegs out.regs t.regs ∧
  Core.Output.Header t.mem (sp + 56) array (array + 72) (array + 96) ∧
  Eval.Payload.Appended permissions live t.mem array 4
    [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]

/-- Each copy followed by its source release reaches the stack
check with the original signature, key and their new digest. -/
theorem Copied.stacked (run : Copied ptr address array fresh signature key out u)
    (back : Released u t) (done : Hashed signature key ptr address array fresh out) :
    Stacked ptr address array fresh signature key out t := by
  refine ⟨⟨u, run, back⟩, back.effect.1, ?_, run.header back done, run.append back done⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, loop, _⟩ := run
  exact fun j hj => (back.effect.2.1 j hj).trans (loop j hj)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every represented pair of pushes reaches the RV64 depth
test with the computed HASH160 in the third slot, for every
choice of scratch memory at the four hash calls. -/
theorem stackResult {input : TxIn} {coin : Coin} {signature key : Script.Token}
    {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array fresh _ out =>
        ∃ t, Stacked ptr address array fresh signature.data key.data out t) := by
  apply (hashReturned seq pk size).continueWith
  intro _ _ _ _ _ _ done origin _
  obtain ⟨_, allocated⟩ :=
    done.allocate origin size (seq.bounds signature (by simp)).2 (seq.bounds key (by simp)).2
  obtain ⟨_, copied⟩ := allocated.copy origin size done
  obtain ⟨_, back⟩ := copied.release origin size done
  exact ⟨_, copied.stacked back done⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
