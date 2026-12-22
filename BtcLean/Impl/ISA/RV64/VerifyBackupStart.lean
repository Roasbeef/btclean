import BtcLean.Impl.ISA.RV64.VerifyBackupPair
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureMemory

/-!
  # Reaching the RV64 two-slot copy loop

  The vector allocation size comes from the two pointers in the
  actual stack header. The following spill records the allocated
  array so the end of the loop can install it.

  Checked claims:
  * With the P2SH bit set, two slots request 48 bytes at the mapped entry.
  * The copy starts at the original array and stops at its measured end.
  * Only the first three spill words may change.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open SequencePool (headers)
variable {ptr address : Word} {sig key : List UInt8}

open VerifySequenceFixture (frames)

/-- The allocation for the outer vector enters the copy loop with
its pointer, the byte count and the P2SH bit in their spill slots. -/
theorem backupStart (code : BackupCode s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 224) (live : Live r sp 0x6028 s.regs)
    (onFlag : r 13 &&& 1 = 1) (main : s.regs 26 = sp + 56) (ok : s.regs 10 = 1)
    (input : Output.Header s.mem (sp + 56) (headers 2) (headers 2 + 48) (headers 2 + 48)) :
    ∃ t, ViaBackupNew (coreRV64VerifyScriptBase + 748) 48 backup s t ∧
      t.pc = coreRV64VerifyScriptBase + 834 ∧ Live r sp 0x6028 t.regs ∧
      t.regs 26 = sp + 56 ∧ t.regs 18 = s.regs 18 ∧ t.regs 21 = backup ∧
      t.regs 22 = headers 2 ∧ t.regs 27 = headers 2 + 48 ∧
      readLE t.mem sp 8 = 48 ∧ readLE t.mem (sp + 8) 8 = 1 ∧
      readLE t.mem (sp + 16) 8 = backup ∧ Framed s.mem t.mem sp 24 := by
  have safe : DisjointRead sp 24 coreRV64VerifyScriptBase verdictCode.size :=
    EngineWitness.separate (by decide) (by decide +kernel) (.inl (by decide))
  have small : DisjointRead sp 16 coreRV64VerifyScriptBase verdictCode.size :=
    fun i hi => le_trans (by decide : 16 ≤ 24) (safe i hi)
  obtain ⟨call, path, target, link, arg, held, keep, witness, first, last, bit, size, change⟩ :=
    requestStackCopy (depth := 2) code.text small frames.1 frames.2.1 (by decide)
      live onFlag main ok (by decide) (by decide) input.1 input.2.1 code.ex
  rw [← pc] at path
  have site : call.pc = coreRV64OperatorNewBase := target
  have reply := headerReply site held.1 link arg
  have alloc : ViaBackupNew (coreRV64VerifyScriptBase + 748) 48 backup s
      (allocate call backup) := backupAllocation code path site held.1 link arg reply
  have abi := VerifyPairExample.allocated (fun _ => True) call backup
  have stop : (allocate call backup).regs 27 = headers 2 + 48 :=
    (abi.2.1 27 (by decide)).trans last
  have src : (allocate call backup).regs 22 = headers 2 := (abi.2.1 22 (by decide)).trans first
  obtain ⟨t, tail, next, written, active, slot, retained⟩ :=
    saveCopyVector (path.mapped code.text code.ex.2) safe frames.2.1 (by decide)
      (held.resumed abi) (by rw [stop, src]; decide) code.ex
  have route : CheckedTrace permissions (allocate call backup) t := by
    unfold allocate
    rw [link]
    exact tail
  have kept : Framed s.mem call.mem sp 24 :=
    fun a k outside => change _ _ (fun i hi => le_trans (by decide : 16 ≤ 24) (outside i hi))
  have frame : Framed s.mem t.mem sp 24 := by
    rw [written]
    exact Framed.write (by decide) kept
  refine ⟨t, Eval.Numeric.ViaNew.append alloc route, next, active,
    (retained 26 (by decide)).trans ((abi.2.1 26 (by decide)).trans keep),
    (retained 18 (by decide)).trans ((abi.2.1 18 (by decide)).trans witness),
    slot, (retained 22 (by decide)).trans src, (retained 27 (by decide)).trans stop,
    ?_, ?_, ?_, frame⟩
  · rw [written]
    have gap : DisjointRead (sp + 16) 8 sp 8 := EngineWitness.separate
      (by decide) (by decide) (by decide)
    exact (gap.read_store _ _).trans size
  · rw [written]
    have gap : DisjointRead (sp + 16) 8 (sp + 8) 8 := DisjointRead.atOffsets _ (by decide)
    exact (gap.read_store _ _).trans bit
  · rw [written, readLE_store64]
    rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
