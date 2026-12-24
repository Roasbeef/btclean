import BtcLean.Impl.ISA.X86.VerifyUnlockStrictRequest

/-!
  # Strict DER compact response readback

  The reply contract is unchanged. The low return integer and
  all result bytes come from the original call operands.

  Checked claims:
  * Every reply restores the current frame. An out-of-range pair
    forces the failure branch and a zero object before the next call.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right input output : List UInt8} {m : Memory} {x z code : Nat}
  {y k b e w q s t u c out : State} {deep reset : Bool}
  {sig : Nat → Nat → Vector UInt8 64} {encode : Point → Vector UInt8 64}

/-- Every compact reply retains the key object, saved DER words
and live checker frame. Its actual destination and return integer
agree with the measured 64-byte request. -/
theorem StrictRequest.resume (h : StrictRequest reset input b e t s)
    (reply : PairReply sig s u) :
    StrictFrame b e u ∧ u.pc = strictLink reset ∧ u.regs 4 = derSP ∧
    ∃ code, (u.regs 0).truncate 32 = BitVec.ofNat 32 code ∧
      CompactResult sig input code (ShaReply.argument u.mem (verifySP + 64) 64) := by
  obtain ⟨code, bytes, result, post⟩ := reply
  have frame := post.frame
  rw [h.top, h.args.1] at frame
  have changed : Scan.Framed s.mem u.mem 0x27000 984 := by
    intro a n gap
    exact frame a n (fun j hj =>
      (by decide : (derSP - 8).toNat - 0x27000 ≤ 984).trans (gap j hj))
      (gap.storeField 912 64 (by decide))
  have saved : DerSaved e u.mem := by
    simpa (disch := exact separate (by decide) (by decide) (by decide)) only
      [DerSaved, frame] using h.live.saved
  have same := post.keepsKey (by rw [h.top]; decide) h.args.1
  obtain ⟨_, _, r12, r13, r14, r15⟩ := post.kept
  refine ⟨⟨⟨r12.trans h.live.ptr.1, r13.trans h.live.ptr.2⟩,
    ⟨r14.trans h.live.kept.1, r15.trans h.live.kept.2⟩,
    ⟨post.thread.1.trans h.live.thread.1, post.thread.2⟩, saved, same.trans h.live.key,
    fun a n gap => (changed a n gap).trans (h.live.frame a n gap)⟩,
    post.link.1.trans h.request.saved.1, ?_, code, post.result, ?_⟩
  · rw [post.link.2, h.top]
    rfl
  rw [← h.args.1, post.installedBytes]
  rw [h.bytes] at result
  exact result

/-- A fitting but out-of-range pair returns zero and clears the
result object before the caller begins the second reset. -/
theorem StrictRequest.failed (h : StrictRequest false
      (compactField left ++ compactField right) b e t s)
    (lo : left.length ≤ 32) (hi : right.length ≤ 32)
    (bad : ¬(natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder))
    (reply : PairReply sig s u) :
    StrictFrame b e u ∧ u.pc = coreAMD64ParseDerLaxBase + 782 ∧ u.regs 4 = derSP ∧
      (u.regs 0).truncate 32 = 0 ∧ ShaReply.argument u.mem (verifySP + 64) 64 = zero := by
  obtain ⟨live, pc, top, code, rax, result⟩ := h.resume reply
  have pair : Pair32 (compactBody left right) (compactField left) (compactField right) :=
    ⟨compactField_length lo, compactField_length hi, rfl⟩
  rw [← compactField_value left, ← compactField_value right] at bad
  obtain ⟨rfl, bytes⟩ := (pair.compact_overflow bad).1.mp result
  exact ⟨live, pc, top, rax, bytes⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
