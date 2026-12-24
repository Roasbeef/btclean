import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInitial
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubReply

/-!
  # RV64 SHA construction inside SignatureHash

  The constructor is the same code called by HASH160. The signing
  caller supplies a different stack frame, receiver and return link.

  Checked claims:
  * The CALL and RET bind the signing receiver to this constructor.
  * The callee returns with the stack restored, all nonvolatile
    registers preserved and the exact initial hash state.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable [supplied : Core.CallerMemory (BitVec 64)] {script : List UInt8}

/-- The constructor called from SignatureHash uses the supplied local
receiver and returns to the instruction following the linked call. -/
theorem initReceiver (pc : s.pc = coreRV64Sha256CtorBase)
    (link : s.regs 1 = coreRV64SignatureHashBase + 228)
    (top : s.regs 2 = hashFrame) (ctx : s.regs 10 = context)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (guard : readLE s.mem 0x6028 8 = 0xc0ffee) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = coreRV64SignatureHashBase + 228 ∧
      ParserKept s.regs t.regs ∧ t.mem = ready s.mem ∧ Core.Sha.Initial t.mem context := by
  have code : Text.Mapped coreRV64Sha256CtorBase coreRV64Sha256Ctor s.mem :=
    image.mapped size (imageIndex coreRV64Sha256CtorBase) rfl (by decide +kernel)
  have ex := executable .sha256Ctor (by decide +kernel)
  have cell : readLE s.mem 0xd04a98 8 = 0x6028 := image.field size rfl (by decide)
  obtain ⟨a, start, first, stack, ptr, ra, dst, same, memory⟩ :=
    shaPrologueAt code ex top (writableAt (by decide)) cell guard
  rw [← pc] at start
  have room (off : Word) (h : off ∈ [0, 4, 8, 12, 16, 20, 24, 28]) :
      DataAccess permissions.writable (context + off) 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact writableAt (by decide)
  obtain ⟨b, body, second, keep, written⟩ :=
    shaStoresAt (start.mapped code ex.2) ex (dst.trans ctx) room
  rw [← first] at body
  rw [memory, dst, ctx] at written
  change b.mem = started s.mem at written
  have canary : readLE b.mem (base + 8) 8 = readLE b.mem 0x6028 8 := by
    rw [written]
    exact started_guard guard
  have ret := (keep 1 (by decide)).trans (ra.trans link)
  have even : b.regs 1 &&& ~~~1 = b.regs 1 := by rw [ret]; decide
  obtain ⟨t, done, resume, spEq, held, finish⟩ :=
    shaReturnAt (base := base) (body.mapped (start.mapped code ex.2) ex.2) ex
      ((keep 2 (by decide)).trans stack) ((keep 10 (by decide)).trans (dst.trans ctx))
      ((keep 14 (by decide)).trans ptr) even canary
      (writableAt (by decide)) (writableAt (by decide)) (access (by decide)) (access (by decide))
      (away (by decide)) (away (by decide)) (away (by decide)) (away (by decide))
  rw [← second] at done
  have result : t.mem = ready s.mem := by rw [finish, written, ret]; rfl
  refine ⟨t, start.trans (body.trans done), resume.trans ret, ?_, result,
    result.symm ▸ ready_initial s.mem⟩
  intro j hj
  by_cases sp : j = 2
  · subst j
    exact spEq.trans top.symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  refine (held j ?_).trans ((keep j (by omega)).trans (same j ?_))
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
