import BtcLean.Impl.ISA.X86.EvalDeletionReadback
import BtcLean.Impl.ISA.X86.VerifyUnlockFindScanned

/-!
  # The state before the linked deletion epilogue

  At the common epilogue the original script either survived
  unchanged or holds a four-byte result. The count is the same
  register tested at exhaustion, independent of the output size.

  Checked claims:
  * Only the child frame and script object may change.
  * A miss restores the original script without a final move.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

/-- The caller loses no reads outside the entire helper frame and
the destination script object, which includes its direct count. -/
def FindWrites (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead findScratch 288 a n → DisjointRead scriptCode 32 a n →
    readLE heap a n = readLE m a n

/-- The actual count, caller saves, guard, and published inline script
are available before the helper's linked return. -/
structure FindPrepared (r : Nat → Word) (bytes : List UInt8) (deleted : Nat)
    (s : State) : Prop where
  /-- The PC is at the saved guard check. -/
  pc : s.pc = coreAMD64FindAndDeleteBase + 1095
  /-- The code remains mapped. -/
  code : Mapped coreAMD64FindAndDeleteBase coreAMD64FindAndDelete s.mem
  /-- The caller saves, guard and link survived publication. -/
  saved : FindSaved r s.mem
  /-- The helper stack and thread state are still live. -/
  frame : s.regs 4 = findSP ∧ s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- R13 holds the number of removed occurrences. -/
  count : s.regs 13 = word deleted
  /-- The direct length is the number of published bytes. -/
  length : readLE s.mem (scriptCode + 28) 4 = word bytes.length
  /-- Every live byte in the destination is the intended result. -/
  script : Core.ScriptRange s.mem scriptCode (scriptCode + word bytes.length) bytes

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original program remains the result on the zero-match branch,
including the skip of the conditional deallocation. -/
theorem FindRead.noChange (read : FindRead hash signature buffer r 25 0
    (Script.payToPubKeyHashScript hash) 0 false s) (size : hash.length = 20) :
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
