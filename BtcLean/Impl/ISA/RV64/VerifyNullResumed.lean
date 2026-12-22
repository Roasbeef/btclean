import BtcLean.Impl.ISA.RV64.VerifyVectorFramedResult
import BtcLean.Impl.ISA.RV64.VerifyNullSigCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultState

/-!
  # The interpreter after the empty signature helper returns

  Checked claims:
  * The returned state has the original opcode, reader, array, key bytes and a zero decision.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifyWitness (away)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {address array : Word} {hash key : List UInt8} {s t u v b : State}
open VerifyWitness (sp)
open Core.SequencePool (reader)
open Verify (child)
open Eval.Dup (LoopRegs)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked false return preserves each input slot, the locking program and caller fields. -/
theorem NullSigResult.resumeAt {ctx dst : LoopFrame} (back : NullSigResult t u v)
    (call : VectorAtSigCall hash [] key 0 address array s t ctx)
    (flags : dst.flags = ctx.flags) (region : dst.reserved = ctx.reserved)
    (carry : ∀ r, ctx.caller r s.mem → dst.caller r v.mem) :
    VectorFramedResult hash [] key 0 address array false v dst := by
  have h := back.helper
  have read {a : Word} {k : Nat}
      (gap : DisjointRead deleteScratch 576 a k) (top : DisjointRead (child sp) 16 a k)
      (byte : DisjointRead (child sp + 202) 1 a k) :
      readLE v.mem a k = readLE s.mem a k := by
    rw [back.published.2 a k gap byte, call.mem]
    exact sigMemory_read _ top byte
  obtain ⟨_, _, _, op, header, entry⟩ := call.entry
  have keep : LoopRegs s.regs v.regs :=
    fun j hj => (h.loop j hj).trans (call.preserved j hj)
  have prior := entry.preserved (t := ⟨v.pc, v.regs, s.mem⟩) rfl keep
  obtain ⟨r, stackArg, obj, caller, values⟩ := prior.caller
  have low : ∀ i : Nat, i + 8 ≤ 96 →
      readLE v.mem (child sp + 24 + word i) 8 =
      readLE s.mem (child sp + 24 + word i) 8 := by
    intro i hi
    apply read
    all_goals exact (show DisjointRead _ _ (child sp + 24) 96 from away (by decide)).field i 8 hi
  have high : ∀ i : Nat, i + 8 ≤ 144 →
      readLE v.mem (child sp + 208 + word i) 8 =
      readLE s.mem (child sp + 208 + word i) 8 := by
    intro i hi
    apply read
    all_goals exact (show DisjointRead _ _ (child sp + 208) 144 from away (by decide)).field i 8 hi
  have readerOk : Core.Output.Header v.mem (child sp + 312)
      (reader 20) (reader 20) (reader 20 + 20) := by
    apply header.after
    intro i hi
    apply read
    all_goals exact (show DisjointRead _ _ (child sp + 312) 24 from away (by decide)).field i 8 hi
  have code : ImageAt hash v.mem := by
    intro a loc
    have loaded := call.active.image a loc
    unfold staticByte at loc
    have gap {q : Word} {k : Nat} (b : 0x7000 ≤ q.toNat ∧ q.toNat + k ≤ 0x8000) :
        DisjointRead q k a 1 := away (by omega)
    have eq := back.published.2 a 1 (gap (by decide)) (gap (by decide))
    rw [readByte, readByte] at eq
    apply Eq.trans _ loaded
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  obtain ⟨⟨a, b, c⟩, mask, cost, depth, policy, first, last, slots⟩ := entry.control
  have storage : Eval.Payload.Initial.Slots permissions dst.reserved v.mem (sp + 56)
      [(0, []), (address, key)] array 4 (reader 20) 20 := by
    rw [region]
    have old := call.active.store
    refine ⟨old.pos, old.fits, old.header.after ?_, old.afterReads ?_, old.reader⟩
    · intro i hi
      exact back.published.2 _ _ ((away (by decide)).field i 8 hi)
        ((away (by decide)).field i 8 hi)
    exact fun a k _ gap => back.published.2 a k (gap _ _ (ctx.span (by decide)))
      (gap _ _ (ctx.span (by decide)))
  rw [← flags] at slots
  have inv : v.regs 20 = t.regs 20 := h.preserved.2.2.2.2.2.2.2.2.1
  refine ⟨h.pc, h.success, h.resultByte, ?_, readerOk, inv.trans call.inverse,
    code, ⟨⟨(low 0 (by decide)).trans a, (low 8 (by decide)).trans b,
      (low 16 (by decide)).trans c⟩, (low 40 (by decide)).trans mask,
      (low 48 (by decide)).trans cost, (low 72 (by decide)).trans depth,
      (low 88 (by decide)).trans policy, (high 128 (by decide)).trans first,
      (high 136 (by decide)).trans last, slots.after ⟨low 24 (by decide), low 32 (by decide),
        low 56 (by decide), low 64 (by decide)⟩⟩,
    prior.baseVersion, ⟨r, stackArg, obj, carry r caller, values⟩,
    (high 0 (by decide)).trans entry.current, ⟨_, readerOk⟩, storage⟩
  exact (read (away (by decide)) (away (by decide)) (away (by decide))).trans op

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
