import BtcLean.Impl.ISA.RV64.VerifyBackupDigestInputs
import BtcLean.Impl.ISA.RV64.VerifyNullEnter
import BtcLean.Impl.ISA.RV64.VerifyVectorHandler

/-!
  # The array and HASH160 inputs after duplicating the key

  Checked claims:
  * The null entry uses no buffer. The key copies and header array leave the digest slot free.
  * The checked dispatch supplies every input to the shared allocation path.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {s t : State}
open VerifySequenceFixture (live bounded kept)
open SequencePool (headers Earlier)
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array : Word} {key : Script.Token}
open Eval.Payload.Sequence (protect)
open VerifySequencePool (access)
open SequencePool (payload)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {fresh : Word}
open VerifySequenceFixture (imageIndex)

/-- The linked duplicate uses the doubled four-slot array and the
third payload slot. The active bytes are below the next payload. -/
theorem NullHashEntry.layout (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key) :
    array = headers 4 ∧ fresh = payload 2 ∧
    Earlier live [(0, []), (payload 1, key.data), (fresh, key.data)] := by
  obtain ⟨_, dup, _⟩ := h.path
  obtain ⟨_, _, step⟩ := dup.path
  have early : Earlier live [(0, []), (payload 1, key.data)] :=
    (Eval.Payload.Initial.earlierZero bounded).append (by decide) seq.bounds.2
  obtain ⟨slots, dest⟩ := VerifySequencePool.hashLayout rfl step
  refine ⟨slots, dest, ?_⟩
  rw [dest]
  exact early.append (by simp) seq.bounds.2

/-- Reusing the released reader slot for the digest preserves
all four header slots, both key buffers and the saved key. -/
theorem NullHashEntry.space (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key) :
    Heap.Fresh (protect lockLive
      [(0, []), (payload 1, key.data), (fresh, key.data)] array 4)
        permissions.readable permissions.writable 0 0 (SequencePool.reader 20) 20 := by
  obtain ⟨rfl, _, early⟩ := h.layout seq
  exact SequencePool.reader_fresh access (belowReader early (by simp) (by decide))
    (by decide : 0 ≤ 520) (by decide) (by decide)

/-- The three occupied slots and actual locking registers satisfy
the interpreter's original ownership contract. -/
theorem NullHashEntry.active (h : NullHashEntry flags sig hash key array fresh s t) :
    Eval.Payload.Sequence.Incoming permissions live t.mem s.regs
      [(0, []), (payload 1, key.data), (fresh, key.data)] array 4 := by
  obtain ⟨pos, fits, header, ⟨entries, owned, slots⟩, _, _⟩ := h.stack
  refine ⟨pos, fits, header, ⟨entries, owned.restrict moreLive,
    StackItems.restrictFresh slots (fun _ => StackItems.mono moreLive)⟩, ?_, ?_⟩
  all_goals
    rw [h.lock.call.2.2.2.2.2.2.2.1]
    exact kept (by decide)

/-- Forgetting the extra reservation gives the original ownership
contract for HASH160. The state, register file and bytes do not change. -/
theorem NullHashEntry.inputs (h : NullHashEntry flags sig hash key array fresh s t)
    (size : hash.length = 20) :
    KeyHash.VectorInput hash [] key.data 0 (payload 1) array fresh t := by
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172]) : List UInt8).length ≤ 10000 :=
    by simp [size]
  have alloc := VerifySequenceFixture.text small .allocate
    (imageIndex coreRV64OperatorNewBase) rfl (by decide +kernel)
  obtain ⟨saved, exit⟩ := h.exit
  exact ⟨h.target.1, h.target.2.1, h.reader.1, h.reader.2.1, h.suffix,
    h.maps alloc (Core.SplitScript.apart (by decide +kernel)), alloc.2.1, h.reader.2.2, h.lib,
    ⟨s.regs, saved, h.lock.call.2.2.1, h.state, exit, h.active⟩, h.maps⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
