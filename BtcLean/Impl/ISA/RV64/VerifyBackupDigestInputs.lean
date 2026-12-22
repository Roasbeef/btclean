import BtcLean.Impl.ISA.RV64.VerifyBackupEnter
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDigest

/-!
  # The flagged RV64 stack at the digest allocator

  The hash path only needs ownership outside the original caller.
  The larger live set also protects the two saved buffers, whose
  addresses are fixed by the preceding calls.

  Checked claims:
  * The reached DUP growth identifies slot four and the third payload.
  * The proposed reader allocation is disjoint from both stacks.
  * The hash path gets all its inputs from this same invocation.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

open VerifySequenceFixture (range regs)

variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}

variable {u v w : State} {fresh : Word}

open VerifySequenceFixture (imageIndex)

/-- The linked duplicate uses the doubled four-slot array and the
third payload slot. The active bytes are below the next payload. -/
theorem HashEntry.layout (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key]) :
    array = headers 4 ∧ fresh = payload 2 ∧
    Earlier live [(ptr, signature.data), (address, key.data), (fresh, key.data)] := by
  obtain ⟨_, un, _⟩ := h.lock.path
  obtain ⟨_, _, _, pushed⟩ := un.path
  obtain ⟨_, dup, _⟩ := h.path
  obtain ⟨_, _, step⟩ := dup.path
  have bounds : ∀ b ∈ ([(ptr, signature.data), (address, key.data)] : Items).map Prod.snd,
      b.length ≤ 520 := by
    simp [(seq.bounds key (by simp)).2, (seq.bounds signature (by simp)).2]
  have early := (VerifySequencePool.pairLayout bounded pushed rfl bounds).2.1
  obtain ⟨slots, dest⟩ := VerifySequencePool.hashLayout rfl step
  refine ⟨slots, dest, ?_⟩
  rw [dest]
  exact early.append (by simp) (seq.bounds key (by simp)).2

/-- Reusing the released reader slot for the digest preserves
all four header slots, three payloads and both saved buffers. -/
theorem HashEntry.space (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key]) :
    Heap.Fresh (protect lockLive
      [(ptr, signature.data), (address, key.data), (fresh, key.data)] array 4)
        permissions.readable permissions.writable 0 0 (SequencePool.reader 20) 20 := by
  obtain ⟨rfl, _, early⟩ := h.layout seq
  exact SequencePool.reader_fresh access (belowReader early (by simp) (by decide))
    (by decide : 0 ≤ 520) (by decide) (by decide)

/-- The three occupied slots and actual locking registers satisfy
the interpreter's original ownership contract. -/
theorem HashEntry.active (h : HashEntry flags sig hash signature key ptr address array fresh s t) :
    Eval.Payload.Sequence.Inherited permissions live t.mem s.regs
      [(ptr, signature.data), (address, key.data), (fresh, key.data)] array 4 := by
  obtain ⟨pos, fits, header, ⟨entries, owned, slots⟩, _, _⟩ := h.stack
  refine ⟨pos, fits, header, ⟨entries, owned.restrict moreLive,
    StackItems.restrictFresh slots (fun _ => StackItems.mono moreLive)⟩, ?_, ?_⟩
  all_goals
    rw [h.lock.call.2.2.2.2.2.2.2.1]
    exact kept (by decide)

/-- Forgetting the extra reservation gives the original ownership
contract for HASH160. The state, register file and bytes do not change. -/
theorem HashEntry.inputs (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (size : hash.length = 20) :
    KeyHash.DigestInput hash signature.data key.data ptr address array fresh t := by
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172]) : List UInt8).length ≤ 10000 :=
    by simp [size]
  have alloc := VerifySequenceFixture.text small .allocate
    (imageIndex coreRV64OperatorNewBase) rfl (by decide +kernel)
  obtain ⟨saved, exit⟩ := h.exit
  exact ⟨h.target.1, h.target.2.1, h.reader.1, h.reader.2.1, h.suffix,
    h.maps alloc (Core.SplitScript.apart (by decide +kernel)), alloc.2.1, h.reader.2.2, h.lib,
    ⟨s.regs, saved, h.lock.call.2.2.1, h.state, exit, h.active⟩, h.maps⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
