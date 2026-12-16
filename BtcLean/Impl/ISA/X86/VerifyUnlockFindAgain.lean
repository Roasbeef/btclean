import BtcLean.Impl.ISA.X86.VerifyUnlockFindRead

/-!
  # From a checked token read to the next copy interval

  Each successful token read supplies its own encoded width. At
  the exclusive end there is no opcode, so the same reader returns
  false and the caller tests the number of removed patterns.

  Checked claims:
  * The next copy interval spans the complete consumed token.
  * At exhaustion the linked trace reaches the publication test.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A successful token read of width n returns to the copy loop
with both endpoint addresses and the retained bytes intact. -/
theorem FindReady.again
    (ready : FindReady hash signature buffer r i bytes deleted s)
    (size : hash.length = 20) (limit : i ≤ 25) (room : bytes.length ≤ 25)
    (parse : ∃ token rest, Scan.read ((Script.payToPubKeyHashScript hash).drop i) =
      some (token, rest) ∧ token.byteSize = n) :
    ∃ t, CheckedTrace permissions s t ∧ FindReads s.mem t.mem ∧
      FindLoop hash signature buffer r (lockAt i) (lockAt (i + n)) bytes deleted t := by
  have ok : ∀ p op value,
      Core.ReadResult ((Script.payToPubKeyHashScript hash).drop i) (lockAt i) p op value →
      value = 1 ∧ p = lockAt (i + n) := by
    obtain ⟨token, rest, read, width⟩ := parse
    intro p op value result
    rw [Core.ReadResult, read] at result
    rw [lockAt_add, ← width]
    exact ⟨result.1, result.2.2⟩
  obtain ⟨u, path, frame, got⟩ := ready.readAt size limit room true ok
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, t, step, site, fs, mem, len, _, regs⟩ :=
    readerAgain (fs := u.fsBase) (f := u.flags) (got.inputs.source.findCode size) ex
      got.slots.stack (readable (by decide)) got.locals.spill got.locals.input room
  have pc : u.pc = coreAMD64FindAndDeleteBase + 433 := got.pc
  rw [← pc] at step
  change CheckedTrace permissions u t at step
  refine ⟨t, path.trans step, by rw [mem]; exact frame, site,
    ⟨(regs 4 (by decide) (by decide)).trans got.slots.stack, fs.trans got.frame.1,
      step.direction.trans got.frame.2⟩,
    (regs 3 (by decide) (by decide)).trans got.slots.cursor, len,
    (regs 13 (by decide) (by decide)).trans got.slots.removed,
    (regs 14 (by decide) (by decide)).trans got.slots.pattern,
    (regs 15 (by decide) (by decide)).trans got.slots.stop, ?_, ?_, ?_⟩
  · rw [mem]
    exact got.inputs
  · rw [mem]
    exact got.saved
  rw [mem]
  exact got.locals

/-- The empty suffix returns false and takes the publication branch
without advancing the cursor or changing the accumulated script. -/
theorem FindReady.exhausted
    (ready : FindReady hash signature buffer r 25 bytes deleted s)
    (size : hash.length = 20) (room : bytes.length ≤ 25) :
    ∃ t, CheckedTrace permissions s t ∧ FindReads s.mem t.mem ∧
      FindRead hash signature buffer r 25 0 bytes deleted false t := by
  apply ready.readAt size (by decide) room
  intro p op value result
  have empty := List.drop_eq_nil_of_le (Spend.keyHashLength size).le
  rw [empty, Core.ReadResult, Scan.read] at result
  exact ⟨result.1, result.2.2.trans (BitVec.add_zero _)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
