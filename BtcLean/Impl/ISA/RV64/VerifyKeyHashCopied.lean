import BtcLean.Impl.ISA.RV64.MemmoveRestrict
import BtcLean.Impl.ISA.RV64.VerifyKeyHashVacant

/-!
  # The linked RV64 HASH160 copy through memmove

  The loader supplies the checked stub and resolved entry.
  The same concrete move service that handles larger pushes
  copies the local digest into the vacant payload slot.

  Checked claims:
  * The linked transfer and response preserve all retained bytes.
  * The destination contains HASH160 of the selected key.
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

/-- A reached PLT call and response place the local digest in
the third slot's allocation while retaining every other live byte. -/
def Copied (ptr address array fresh : Word) (signature key : List UInt8) (out u : State) : Prop :=
  let keep := retained ptr address array signature key
  ∃ b call, Allocated ptr address array fresh signature key out b ∧
    CheckedTrace permissions b call ∧ call.pc = 0 + coreRV64MemmovePLTBase ∧
    call.mem = reserved b.mem ∧
    Memmove.Via permissions keep respond 0x5300 (coreRV64EvalScriptBase + 1960)
      (child sp) (reader 20) (payload 2) 20 call u ∧
    u.pc = coreRV64EvalScriptBase + 1960 ∧ u.regs 10 = payload 2 ∧
    u.regs 8 = headers 4 + 48 ∧ u.regs 20 = 20 ∧ u.regs 25 = reader 20 ∧
    LoopRegs out.regs u.regs ∧ Tokenizer.Keeps keep call.mem u.mem ∧
    ∀ i, ∀ hi : i < (Hash160.hash160 key).length,
      u.mem (payload 2 + word i) = (Hash160.hash160 key)[i].toBitVec

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked interpreter supplies both live addresses and the
twenty-byte length. The resolved copy returns the destination and
places HASH160 of the actual key there, preserving the reservation. -/
theorem Allocated.copyFrom {extra : Word} {n : Nat}
    (run : Allocated ptr address array fresh signature key out b)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (done : Hashed signature key ptr address array fresh out) :
    DisjointRead extra n (payload 2) 20 →
    ∃ u, Copied ptr address array fresh signature key out u ∧
      Tokenizer.Keeps (Core.StackItems.withRegion (retained ptr address array signature key)
        extra n) (reserved b.mem) u.mem := by
  intro gap
  have loaded := run.moveFrom origin size
  have head := run.source done
  have saved := run
  obtain ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space, pc, dst, slot, len, loop,
    mem, mapped⟩ := run
  obtain ⟨_, top, digest, source, _, ex, _, _, stack⟩ := done
  have s2 := (loop 2 (by decide)).trans top
  obtain ⟨call, path, target, link, toPtr, fromPtr, count, held, index, width, src, effect⟩ :=
    transfer mapped ex s2 dst slot len stack.contents.2.2.2.1 head.1 head.2.1
  rw [← pc] at path
  have aligned := (held 2 (by decide)).trans s2
  have read := source.1.2.1
  have range : Span (retained ptr address (headers 4) signature key) (reader 20) 20 :=
    protectSpan (regionSpan live (by decide))
  let prior := retained ptr address (headers 4) signature key
  let more := Core.StackItems.withRegion prior extra n
  have sub : ∀ a, prior a → more a := fun _ h => .inl h
  have room := Core.StackItems.extendFresh space gap
  have even : call.regs 1 &&& ~~~1 = call.regs 1 := by rw [link]; decide
  obtain ⟨u, via, result⟩ := Memmove.invoke (r := call.regs) (n := 20)
    (effect.symm ▸ loaded) (VerifySequencePool.moves _)
    (by rw [aligned]; decide) even count (by decide) (by decide)
    (fromPtr.symm ▸ read) (fromPtr.symm ▸ range.mono sub) (toPtr.symm ▸ room.2.1)
    (toPtr.symm ▸ room.1.2.2)
  have eta : (⟨0 + coreRV64MemmovePLTBase, call.regs, call.mem⟩ : State) = call := by
    rw [← target]
  rw [eta] at via result
  rw [link, aligned, fromPtr, toPtr] at via
  have keep := result.1.2.2
  rw [effect] at keep
  obtain ⟨back, value, bytes⟩ := result.restrict sub
  refine ⟨u, ⟨b, call, saved, path, target, effect, via.restrict sub range,
    back.1.trans link, value.trans toPtr,
    (back.2.1 8 (by decide)).trans index, (back.2.1 20 (by decide)).trans width,
    (back.2.1 25 (by decide)).trans src,
    fun j hj => (held.resume back j hj).trans (loop j hj), back.2.2, ?_⟩, keep⟩
  rw [fromPtr, toPtr, effect, mem] at bytes
  intro i hi
  have fit : i < 20 := by simpa only [Hash160.hash160_length] using hi
  have clear : DisjointRead (headers 4 + 48) 24 (reader 20) 20 := away (by decide)
  exact (bytes i fit).trans ((reservedFrame.byte clear fit).trans
    ((clearedFrame.byte clear fit).trans
      ((poppedFrame.byte (away (by decide)) fit).trans (digest.2 i hi))))

/-- The original hash return copies the digest to the vacant slot. -/
theorem Allocated.copy (run : Allocated ptr address array fresh signature key out b)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (done : Hashed signature key ptr address array fresh out) :
    ∃ u, Copied ptr address array fresh signature key out u := by
  have gap : DisjointRead (reader 20) 20 (payload 2) 20 := away (by decide)
  obtain ⟨u, copied, _⟩ := run.copyFrom origin.history size done gap
  exact ⟨u, copied⟩

/-- Each sequence of four crypto replies reaches the same copy
of the digest into stack-owned memory. -/
theorem copyResult {input : TxIn} {coin : Coin} {signature key : Script.Token}
    {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array fresh _ out =>
        ∃ u, Copied ptr address array fresh signature.data key.data out u) := by
  apply (hashReturned seq pk size).continueWith
  intro _ _ _ _ _ _ done origin _
  obtain ⟨_, allocated⟩ :=
    done.allocate origin size (seq.bounds signature (by simp)).2 (seq.bounds key (by simp)).2
  exact allocated.copy origin size done

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
