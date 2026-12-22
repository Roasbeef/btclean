import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemdBody
import BtcLean.Impl.ISA.RV64.VerifyVectorRipemd

/-!
  # The RIPEMD-160 constructor on this call

  Checked claims:
  * The constructor initializes the receiver and preserves the input bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

variable {r : Nat → Word}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The actual constructor guard test succeeds, and the checked
return reaches the caller with a zero count and all five IV words. -/
theorem VectorRipemdEntry.initialize {sig hash signature key : List UInt8}
    {src address array fresh : Word} {one two : Memory} {x z v : State}
    (entry : VectorRipemdEntry sig hash signature key src address array fresh one two x z v start) :
    ∃ w, RipemdInitialized v w := by
  obtain ⟨prior, _, _, _, pc, link, top, ctx, saved, _, _, _, _, _, _,
    cell, value, image, helpers, _⟩ := entry
  have exec := prior.writing.exec
  obtain ⟨code, ex, _⟩ := helpers.ripemd160Ctor
  obtain ⟨a, start, first, stack, ptr, ra, dst, same, memory⟩ :=
    ripemdPrologue (r := v.regs) code ex top cell value
  rw [← pc] at start
  obtain ⟨b, body, second, keep, written⟩ :=
    ripemdStores (start.mapped code ex.2) ex (dst.trans ctx)
  rw [← first] at body
  rw [memory, dst, ctx] at written
  have guard : readLE b.mem (child sp + -24) 8 = readLE b.mem 0x6028 8 := by
    rw [written]
    exact enteredRipemd_guard value
  obtain ⟨w, done, resume, spEq, held, finish⟩ :=
    ripemdReturn (body.mapped (start.mapped code ex.2) ex.2) ex
      ((keep 2 (by decide)).trans stack) ((keep 10 (by decide)).trans (dst.trans ctx))
      ((keep 14 (by decide)).trans ptr) ((keep 1 (by decide)).trans (ra.trans link)) guard
  rw [← second] at done
  have run : CheckedTrace permissions v w := start.trans (body.trans done)
  have equal (j : Nat) (hj : j ∉ [1, 2, 13, 14, 15]) : w.regs j = v.regs j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    refine (held j ?_).trans ((keep j (by omega)).trans (same j ?_))
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have result : w.mem = constructedRipemd v.mem := by
    rw [finish, written, keep 1 (by decide), ra, link]
    rfl
  refine ⟨w, run, resume, spEq, (equal 8 (by decide)).trans saved,
    equal 20 (by decide), ?_, result, result.symm ▸ constructedRipemd_initial v.mem,
    run.mapped image exec.2, helpers.after run⟩
  intro j hj
  by_cases isSp : j = 2
  · subst j
    exact spEq.trans top.symm
  apply equal
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
