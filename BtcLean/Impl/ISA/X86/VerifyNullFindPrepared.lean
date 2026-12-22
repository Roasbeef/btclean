import BtcLean.Impl.ISA.X86.VerifyNullFindComplete

/-!
  # The zero count skips replacement of the locking script

  Checked claims:
  * The count test leaves the program, its length and the saved caller frame intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp low)
open Eval.Deletion Eval.InlineInsert
open BtcLean.Script (payToPubKeyHashScript)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {m heap : Memory} {array cursor data : Word}
  {r : Nat → Word} {bytes frag : List UInt8} {flags : Script.Flags}
  {i n h deleted : Nat} {origin start v u entry s t z stub back done out x y : State}
  {last first middle after : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The original program remains the result on the zero-match branch,
including the skip of the conditional deallocation. -/
theorem NullFindRead.noChange (read : NullFindRead hash r 25 0
    (Script.payToPubKeyHashScript hash) false s) (size : hash.length = 20) :
    ∃ t, CheckedTrace permissions s t ∧ t.mem = s.mem ∧
      FindPrepared r (Script.payToPubKeyHashScript hash) 0 t := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have code := read.inputs.source.findCode size
  obtain ⟨_, u, path, site, fs, mem, regs⟩ :=
    resultBranch (f := s.flags) (fs := s.fsBase) code ex read.slots.removed (by decide)
  have pc : s.pc = coreAMD64FindAndDeleteBase + 895 := read.pc
  rw [← pc] at path
  change CheckedTrace permissions s u at path
  have atTest : u.pc = coreAMD64FindAndDeleteBase + 1136 := site
  have length := Spend.keyHashLength size
  have spill := read.locals.spill
  rw [length] at spill
  obtain ⟨_, t, step, next, tls, kept, same⟩ := noMatch (r := u.regs) (fs := u.fsBase)
    (f := u.flags) code ex (regs ▸ read.slots.stack) (readable (by decide)) spill
  rw [← atTest, ← mem] at step
  have run : CheckedTrace permissions s t := path.trans step
  refine ⟨t, run, kept, next, kept ▸ code, kept ▸ read.saved,
    ⟨by rw [same, regs]; exact read.slots.stack, tls.trans (fs.trans read.frame.1),
      run.direction.trans read.frame.2⟩, ?_, ?_, ?_⟩
  · rw [same, regs]
    exact read.slots.removed
  · rw [kept, length]
    exact read.inputs.length
  rw [kept, length]
  exact read.inputs.script

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
