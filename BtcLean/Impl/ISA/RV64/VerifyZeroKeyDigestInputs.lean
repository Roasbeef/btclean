import BtcLean.Impl.ISA.RV64.VerifyBackupDigestInputs
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyEnter
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyHashFrame

/-!
  # The array and HASH160 inputs after duplicating the key

  Checked claims:
  * Both key slots are null and the header array leaves the digest slot free.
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
open Eval.Payload.Initial (zeroKeyItems)
variable {s t : State}
open VerifySequenceFixture (live bounded kept)
open SequencePool (headers Earlier)
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array : Word} {signature : Script.Token}
open Eval.Payload.Sequence (protect)
open VerifySequencePool (access)
open SequencePool (payload)
/-- The first payload slot is occupied exactly for a nonempty signature. -/
abbrev firstPtr (xs : List UInt8) : Word := signaturePtr (payload 0) xs

variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {fresh : Word}
open VerifySequenceFixture (imageIndex)

/-- The null duplicate introduces no additional occupied payload bytes.
The hash allocator can use the same buffer with both selector values. -/
theorem ZeroKeyHashEntry.space (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op) :
    Heap.Fresh (protect lockLive
      (zeroKeyItems signature.data ++ [(0, [])]) (headers 4) 4)
        permissions.readable permissions.writable 0 0 (SequencePool.reader 20) 20 := by
  have initial := zeroKeyEarlier (Spend.ZeroKeyPush.pair_iff.mp seq).2.2.2.1
  have early : Earlier live (zeroKeyItems signature.data ++ [(0, [])]) := by
    simpa [Earlier, StackItems.withItems, zeroKeyItems] using
      initial.append (data := []) (by simp [zeroKeyItems]) (by decide)
  have size := h.stack.fits
  exact SequencePool.reader_fresh access (belowReader early (size.trans (by decide)) (by decide))
    (by decide : 0 ≤ 520) (by decide) (by decide)

/-- The three occupied slots and actual locking registers satisfy
the interpreter's original ownership contract. -/
theorem ZeroKeyHashEntry.active (h : ZeroKeyHashEntry flags sig hash signature s t) :
    Eval.Payload.Sequence.Incoming permissions live t.mem s.regs
      (zeroKeyItems signature.data ++ [(0, [])]) (headers 4) 4 := by
  obtain ⟨pos, fits, header, ⟨entries, owned, slots⟩, _, _⟩ := h.stack
  refine ⟨pos, fits, header, ⟨entries, owned.restrict moreLive,
    StackItems.restrictFresh slots (fun _ => StackItems.mono moreLive)⟩, ?_, ?_⟩
  all_goals
    rw [h.lock.call.2.2.2.2.2.2.2.1]
    exact kept (by decide)

/-- Forgetting the extra reservation gives the original ownership
contract for HASH160. The state, register file and bytes do not change. -/
theorem ZeroKeyHashEntry.inputs (h : ZeroKeyHashEntry flags sig hash signature s t)
    (size : hash.length = 20) :
    KeyHash.VectorInput hash signature.data [] (firstPtr signature.data) 0 (headers 4) 0 t := by
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172]) : List UInt8).length ≤ 10000 :=
    by simp [size]
  have alloc := VerifySequenceFixture.text small .allocate
    (imageIndex coreRV64OperatorNewBase) rfl (by decide +kernel)
  obtain ⟨saved, exit⟩ := h.exit
  exact ⟨h.target.1, h.target.2.1, h.reader.1, h.reader.2.1, h.suffix,
    h.maps alloc (Core.SplitScript.apart (by decide +kernel)), alloc.2.1, h.reader.2.2, h.lib,
    ⟨s.regs, saved, h.lock.call.2.2.1, h.state, exit, h.active⟩, h.maps⟩

/-- The linked caller enters SHA-256 Write on the duplicate, with
the actual handler state retained in the allocation witness. -/
theorem ZeroKeyHashEntry.write (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op) (size : hash.length = 20) :
    ∃ x, KeyHash.EmptyWriting sig hash signature.data [] (firstPtr signature.data)
      0 (headers 4) 0 x (Eq t) := by
  have start := h.inputs size
  have space := h.space seq
  have ready : Heap.Fresh (protect live
      (zeroKeyItems signature.data ++ [(0, [])]) (headers 4) 4)
        permissions.readable permissions.writable 0 0 (SequencePool.reader 20) 20 :=
    StackItems.restrictFresh space (fun _ held =>
      held.elim (fun older => .inl (StackItems.mono moreLive older)) .inr)
  obtain ⟨call, out, buffer⟩ := start.acquire (sig := sig) (start := Eq t) rfl ready
  obtain ⟨back, u, reached⟩ := buffer.beginVectorSha start size
  obtain ⟨v, ctor⟩ := reached.callSha start size
  exact ctor.writeEmpty rfl rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
