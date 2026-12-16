import BtcLean.Impl.ISA.X86.VerifyUnlockDisposeSaved

/-!
  # Returning zero to the x86-64 CHECKSIG helper

  The delete response is volatile. The checker reloads the false
  byte and reaches the same epilogue used for an invalid key shape.
  It still has to check its guard and restore all six saved registers.

  Checked claims:
  * Every rejected verifier path with the reached hash entry yields
    a finite checked checker return with EAX zero to EvalChecksig.
  * The original caller frame and both argument vectors survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {v u entry z back t d y q : State}
  {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

/-- A verifier rejection survives deletion of the shortened vector.
The same checker returns zero to its own helper at offset 716. -/
theorem LegacyHashReturn.rejected
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y)
    (failed : VerifyFailed y z) (size : hash.length = 20)
    (bound : signature.length ≤ 520) (good : Spend.HasKeyShape key) :
    letI := Core.Legacy.caller tx i coin
    ∃ entry back, KeyReturned hash signature key ptr address array v u entry back
      (some (RejectedCopy hash signature key ptr address array method v u t z)) := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨entry, start⟩ := h.decision.entry.reached.path
  obtain ⟨q, release⟩ := h.dispose failed size
  have changes := h.changes start good failed release
  have data := h.afterRelease failed release size bound
  obtain ⟨_, _, _, _, _, copied, _⟩ := id start
  obtain ⟨_, _, call⟩ := copied.start.path
  obtain ⟨link, ok, guard, r3, r12, r13, r14, r15, r5⟩ := changes.saved call
  obtain ⟨pc, _, bp, fs, df⟩ := release.returned
  have code := (data.source.checker size).2.2.2
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, a, path, next, tls, mem, zero, rbp⟩ :=
    Eval.Checker.disposed (f := q.flags) (fs := q.fsBase) code ex bp
      (readable (by decide)) release.failed
  rw [← pc] at path
  have trace : CheckedTrace permissions q a := path
  have seg := tls.trans fs
  have resumed := Eval.Checker.finish (f := a.flags) (fs := a.fsBase)
    (Eval.preserve trace code ex) ex (rbp.trans bp) (readable (by decide))
    (by rw [seg]; exact readable (by decide))
    (by rw [mem, seg]; exact guard) (by rw [mem, link]; decide)
  rw [← next] at resumed
  obtain ⟨before, back, steps, decoded, ret, site, same, thread, rsp, value,
    bx, a12, a13, a14, a15, fp, _⟩ := resumed
  have through : CheckedTrace permissions q back := trace.trans (steps.tail ret)
  have kept := same.trans mem
  rw [mem] at site bx a12 a13 a14 a15 fp
  refine ⟨entry, back, copied.start, ⟨start, q, release, before, back,
    trace.trans steps, decoded, ret, rfl⟩, ⟨site.trans link, value.trans zero⟩,
    kept.symm ▸ changes, ⟨rsp, thread.trans seg, through.direction.trans df⟩,
    ?_, by rw [kept]; exact ok, kept.symm ▸ data⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bx.trans r3
  · exact fp.trans r5
  · exact a12.trans r12
  · exact a13.trans r13
  · exact a14.trans r14
  · exact a15.trans r15

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
