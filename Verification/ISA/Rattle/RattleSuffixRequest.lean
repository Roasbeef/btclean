import RattleFirstCall
import RattleReleaseRequest
import RattleVerifyReady
import RattleFullTruncatedFour
import BtcLean.Impl.ISA.X86.VerifySuffixPublic

/-!
  # The final array request after an incomplete push

  The ordinary stack proof retains the state before the last array
  request and its first visit to sized delete. Compare the processor
  run at that visit and again at the original caller after RET.

  Checked claims:
  * Eleven cycles reach the exact checked request at any capacity.
  * The concrete service reply reaches the checked terminal state in
    twelve cycles, preserving the caller's frame and error word.
-/

namespace BtcLean.Impl.ISA.X86.Rattle.FullSuffix

open BtcLean.Impl.Btcd.RiscV (Word readLE storeLE)
open SpendImages (coreAMD64VerifyScriptBase)
open TokenizerImages (coreAMD64SizedDeleteBase)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.Full (LastArray)
open VerifyWitness (sp resume)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array : Word} {capacity : Nat} {pre call back out : State}

/-- The processor reaches the same first call as the checked stack
loop, writing only the eight-byte link to the verifier at offset 836. -/
theorem request (h : LastArray flags array capacity pre call back) :
    Runs false { pre with flags := .unknown } call 11 ∧
    call.mem = storeLE 8 pre.mem (sp + 1864#64) (coreAMD64VerifyScriptBase + 836) := by
  have env := h.env
  have text : UserSpan (callee permissions coreAMD64SizedDeleteBase).executable
      coreAMD64VerifyScriptBase part.size := by
    apply callee_span env.code.2.1
    intro i hi hit
    have neq : (coreAMD64VerifyScriptBase + BitVec.ofNat 64 i).toNat <
        coreAMD64SizedDeleteBase.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have endAt : coreAMD64VerifyScriptBase.toNat + part.size ≤
          coreAMD64SizedDeleteBase.toNat := by decide +kernel
      have small : coreAMD64SizedDeleteBase.toNat < 2 ^ 47 := by decide
      omega
    exact (Nat.ne_of_lt neq) (congrArg BitVec.toNat hit)
  obtain ⟨t, path, cycles, memory, args, _⟩ :=
    release_call (p := callee permissions coreAMD64SizedDeleteBase)
      (f := pre.flags) (fs := pre.fsBase) env.code.1 env.access env.write
      (by decide) h.leave rfl h.slots.1.1 h.limit env.target text
  have entry : (⟨coreAMD64VerifyScriptBase + 798, pre.regs, pre.flags, pre.mem, pre.fsBase⟩ :
      State) = pre := by rw [← h.pc]
  rw [entry] at path
  have eq : t = call := first_call_unique path h.first args.1 h.request.2.1.1
  subst t
  exact ⟨by rw [h.pc]; exact cycles, memory⟩

/-- The concrete sized-delete service returns zero on the same memory. -/
theorem resumed (h : LastArray flags array capacity pre call back) :
    back = resume call 0 :=
  Option.some.inj (h.reply.symm.trans (deleteAt h.request.2.1.1))

/-- The actual response restores the saved verifier frame and verdict. -/
theorem ready (h : LastArray flags array capacity pre call back) :
    RetireReady flags false back := by
  obtain ⟨pc, top, tls⟩ := h.request.resume h.abi
  have keep := h.abi.2.2.2.1
  have frame := (h.env.after h.request h.abi.2.2.2.2).1
  rw [h.tls] at frame
  exact ⟨pc, tls.trans h.tls, by rw [resumed h]; rfl, top,
    (keep 5 (by decide)).trans h.bp, (keep 12 (by decide)).trans h.verdict, frame⟩

/-- The processor reaches the same terminal state, including flags and
memory, as the checked guarded return following the actual response. -/
theorem retire (h : LastArray flags array capacity pre call back)
    (returned : Returns permissions back (· = out)) (pc : out.pc = 0x5000) :
    RetireRun flags false back out := by
  obtain ⟨t, run⟩ := (ready h).run
  obtain ⟨_, _, path, _, step, rfl⟩ := returned
  obtain ⟨_, _, checked, _, last, rfl⟩ := run.2.1
  have eq := FullTruncated.terminal_unique (checked.tail last) (path.tail step)
    run.2.2.2.2.1 pc
  exact eq ▸ run

#assert_axioms request
#assert_axioms resumed
#assert_axioms ready
#assert_axioms retire

end BtcLean.Impl.ISA.X86.Rattle.FullSuffix
