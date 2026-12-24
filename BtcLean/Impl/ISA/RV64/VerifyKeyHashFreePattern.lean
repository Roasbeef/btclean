import BtcLean.Impl.ISA.RV64.VerifyKeyHashReleaseBranches

/-!
  # The RV64 signature buffer release

  The release sees the same signature buffer that the growth service
  supplied. The only library effect used is the response at the
  resolved free entry with its actual return link and argument.

  Checked claims:
  * freePattern checks the jump through the installed slot and the
    return from the scoped service to the encoding site.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

open VerifySequencePool (respond)

/-- The free call goes through the checked trampoline. Only the
resolved service may return without executing guest instructions. -/
def ReleasedPattern (s t : State) : Prop :=
  ∃ call back, CheckedTrace permissions s call ∧ call.pc = 0x5600 ∧
    call.regs 1 = coreRV64EvalCheckSigBase + 604 ∧ call.regs 2 = checkFrame ∧
    checkFrame.toNat % 16 = 0 ∧ call.regs 10 = signatureBuffer ∧
    call.mem = s.mem ∧ respond call = some back ∧ back.pc = call.regs 1 ∧
    back.mem = call.mem ∧ CheckedTrace permissions back t

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The external path reaches the real free service with the original
allocation, then joins signature encoding without modifying the caller. -/
theorem freePattern {bits : Word} (site : s.pc = coreRV64EvalCheckSigBase + 594)
    (live : CheckLive array s.regs bits) (count : s.regs 24 = 0)
    (ptr : readLE s.mem pushObject 8 = signatureBuffer)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000) :
    ∃ t, ReleasedPattern s t ∧ t.pc = coreRV64EvalCheckSigBase + 484 ∧
      CheckLive array t.regs bits ∧ GlobalRegs s.regs t.regs ∧ t.mem = s.mem := by
  have code := image.mapped size (imageIndex coreRV64EvalCheckSigBase) rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  obtain ⟨a, path, pc, link, regs, zero, arg, fixed, mem⟩ := callFree code ex live count ptr
  rw [← site] at path
  obtain ⟨call, jump, dest, same, keep⟩ := (image.trace path).free size a.regs
  rw [← pc] at jump
  have through : CheckedTrace permissions s call := path.trans jump
  have ra := (keep 1 (by decide) (by decide)).trans link
  have atBuffer := (keep 10 (by decide) (by decide)).trans arg
  have reply := releaseReply dest ra atBuffer
  have held : CheckLive array call.regs bits := by
    simpa (disch := decide) only [CheckLive, keep] using regs
  obtain ⟨t, run, last, final, kept, heap⟩ :=
    freedNext (through.mapped code ex.2) ex held ((keep 24 (by decide) (by decide)).trans zero)
  rw [← ra] at run
  have sameFixed : GlobalRegs a.regs call.regs :=
    ⟨keep 3 (by decide) (by decide), keep 4 (by decide) (by decide)⟩
  exact ⟨t, ⟨call, _, through, dest, ra, held.1, by decide, atBuffer, same.trans mem,
    reply, rfl, rfl, run⟩, last, final, (fixed.trans sameFixed).trans kept,
    heap.trans (same.trans mem)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
