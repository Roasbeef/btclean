import BtcLean.Impl.ISA.X86.VerifyUnlockStrictJoin
import BtcLean.Impl.ISA.X86.VerifyUnlockStrictRequest
import BtcLean.Impl.ISA.X86.EvalPubKeyStrictWrites

/-!
  # The repeated compact request after overflow

  Both measured causes lead to the same four local stores and
  call. The saved link is below the newly cleared input.

  Checked claims:
  * The checked reset submits 64 zeros to the original compact
    service with the same key and caller frame.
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

/-- Every measured overflow reaches the actual compact call with
all 64 bytes cleared and the distinct reset link. -/
theorem StrictFrame.resetRequest [supplied : Core.CallerMemory (BitVec 64)]
    (h : StrictFrame b e t) (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep) (size : hash.length = 20) (top : t.regs 4 = derSP)
    (reason : (t.pc = coreAMD64ParseDerLaxBase + 367 ∨
      t.pc = coreAMD64ParseDerLaxBase + 848 ∧ t.regs 1 = 1) ∨
      t.pc = coreAMD64ParseDerLaxBase + 782 ∧ (t.regs 0).truncate 32 = 0) :
    ∃ s, StrictRequest true zero b e t s := by
  obtain ⟨c, before, live, site, rsp, ctx⟩ := h.resetPoint entry source size top reason
  have images := (source.afterVerifier (nestedFrame entry.frame live.frame)).parsers size
  have write : UserSpan permissions.writable derSP 64 := writable (by decide) (by decide)
  obtain ⟨_, u, one, pc, fs, mem, stack, input, _, output, context,
      a14, a15, _, a12, a13⟩ :=
    resetInput (f := c.flags) (fs := c.fsBase) images.der.1 images.der.2
      rsp live.ptr.2 write (by decide) (by decide) (by decide) (by decide)
  rw [← site] at one
  have run : CheckedTrace permissions c u := one
  have clear : Scan.Framed c.mem u.mem derSP 64 := by
    rw [mem]
    exact Eval.PubKey.cleared_frame _ _
  have mapped := clear.mapped (Eval.Payload.textAway write images.der.2) images.der.1
  obtain ⟨_, s, two, target, thread, link, sp, src, _, dst, slot, r14, r15, _, r12, r13⟩ :=
    callReset (r := u.regs) (f := u.flags) (fs := u.fsBase) mapped images.der.2
      (by rw [stack]; exact writable (by decide) (by decide))
  rw [← pc] at two
  have path : CheckedTrace permissions c s := run.trans two
  rw [stack] at sp link
  have push : Scan.Framed u.mem s.mem (derSP - 8) 8 := by
    rw [link]
    exact fun _ _ gap => gap.read_store _ _
  have low : Scan.Framed c.mem s.mem 0x27000 784 := fun a n gap =>
    (push a n (gap.storeField 712 8 (by decide))).trans
      (clear a n (gap.storeField 720 64 (by decide)))
  have fresh := live.advance path low (r12.trans a12) (r13.trans a13)
    (r14.trans a14) (r15.trans a15) (thread.trans fs)
  refine ⟨s, StrictRequest.build entry source size (before.trans path) fresh target sp ?_
    (slot.trans (context.trans ctx)) (dst.trans (output.trans live.ptr.1))
    (src.trans input) rfl ?_⟩
  · rw [link, Scan.read_eight]
    rfl
  have gap : DisjointRead (derSP - 8) 8 derSP 64 :=
    separate (by decide) (by decide) (by decide)
  intro j hj
  rw [push.byte gap hj, mem]
  exact cleared_bytes _ _ _ hj

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
