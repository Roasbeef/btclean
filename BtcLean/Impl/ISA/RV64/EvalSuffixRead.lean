import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceCurrent

/-!
  # Failed token reads after successful RV64 data pushes

  Checked claims:
  * A truncated push restores the interpreter with the reader allocation
    and all existing stack items intact. The result, opcode and cursor
    agree with the independent reader.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Suffix

open Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop}
  {bias fn sp guard canary data stop cursor array buf : Word}
  {r : Nat → Word} {m : Memory} {s : State} {cap count : Nat}
  {op : UInt8} {program tail : List UInt8} {items : Items}

/-- A failed read reuses the reader storage and returns to the dispatch
test with a zero result, the invalid opcode and the exact cursor advance. -/
theorem failedRead (setup : Setup p live m r bias fn sp guard canary data stop program)
    (prev : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array count buf cap cursor s)
    (pc : s.pc = bias + coreRV64EvalScriptBase + 372)
    (src : Source p live sp stop r m cursor (op :: tail))
    (bad : Script.Token.read op tail = none) :
    let base := bias + coreRV64EvalScriptBase
    ∃ t, CheckedTrace p s t ∧ t.pc = base + 400 ∧ t.regs 10 = 0 ∧
      readLE t.mem (sp + 204) 4 = 0xff ∧
      Current p live base sp guard canary stop r m items array count buf cap
        (cursor + word (failedAdvance (op :: tail))) t := by
  obtain ⟨site, rs, heap⟩ := s
  dsimp only at pc
  subst site
  obtain ⟨call, path, args⟩ := setup.readerCall prev.frame prev.images prev.regs
  have prog := setup.prog
  have reader := prog.reader
  have env := setup.env
  let base := bias + coreRV64EvalScriptBase
  have ready : Reader p heap base sp guard cursor (op :: tail).length :=
    ⟨prev.images reader.code reader.exec env.reader, reader.exec, reader.safe,
      clearSlots src.low src.safe.1, ⟨by omega, by simpa using src.read.field 0 1 (by simp)⟩,
      reader.read, reader.write, ⟨prev.frame.check.1, prev.frame.check.2.1, reader.cell.2.2⟩,
      reader.key⟩
  obtain ⟨_, head⟩ := prev.vector
  have empty : Output.payload (op :: tail) = [] := by
    rw [Output.payload, Scan.read, bad]
  obtain ⟨_, t, steps, _, step, loc, restored, held, vec, result⟩ :=
    readAgain args prev.regs.1.1 prev.regs.2.2.2.2 prog.access prog.write prog.aligned
      prog.ready.exec.1 ready (src.after prev.frame.prior) prev.cur src.safe.1
      prog.check.2.2.2.2.2.2.1 src.read (protectSpan env.caller) (protectSpan env.child)
      (protectSpan src.span) (protectSpan env.key) prev.stack.reader head (by simp [empty])
  rw [ReadResult, Scan.read, bad] at result
  have keep := reusedFields prev.stack.reader held
  have run := path.trans (steps.tail step)
  refine ⟨t, run, loc, result.1, result.2.1, prev.regs.afterRead args restored,
    prev.frame.afterRead setup.copy.site env.caller (keep.prior (fun _ h => .inl (.inl h))),
    prev.stack.afterRead setup.copy.site keep prev.stack.reader, ⟨_, vec.1⟩, result.2.2, ?_,
    Sequence.versionAfterRead args restored prev.version⟩
  intro a code image ex liveAt
  exact CheckedTrace.mapped run (prev.images image ex liveAt) ex.2

end BtcLean.Impl.ISA.RV64.Eval.Payload.Suffix
