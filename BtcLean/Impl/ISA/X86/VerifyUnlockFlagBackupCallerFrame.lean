import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupLiteralFrame

/-!
  # Both return frames at the end of the flagged hash path

  The locking call keeps the original verifier's saved registers,
  script objects, checker, flags and witness pointer. Its own
  guard and saved registers identify the same invocation at +523.

  Checked claims:
  * Both frames refer to the caller that reached OP_DUP.
  * The conditional P2SH copy changes neither register save area.
  * The later comparison can preserve these fields as one frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)

variable {flags : Script.Flags} {sig hash signature key : List UInt8} {address : Word}
  {m out scratch : Memory} {back call done ripemd fin result ended : State}

/-- The actual locking call, its return data and the outer verifier's
saved arguments, registers and witness pointer still refer to one invocation. -/
def CallerFrame (flags : Script.Flags) (s : State) (m : Memory) : Prop :=
  EvalCall coreAMD64VerifyScriptBase sp 0x6000 (flagRegisters flags)
    523 (flagRegisters flags 6) 2304 s ∧
  Eval.Retained permissions m sp 0x6000 (coreAMD64VerifyScriptBase + 523) s.regs ∧
  Verify.Saved m sp 0xc0ffee (flagRegisters flags) ∧
  Verify.Inputs m sp (flagRegisters flags) ∧
  readLE m (sp + 1952#64) 8 = witness coreAMD64VerifyScriptBase (flagRegisters flags 2) ∧
  readLE m (sp + 1920#64) 8 = sp + 1984#64

/-- All caller and register save fields lie outside the reader,
operation and comparison writes. -/
theorem LiteralKeeps.caller (keep : LiteralKeeps m out) (h : CallerFrame flags s m) :
    CallerFrame flags s out := by
  unfold LiteralKeeps at keep
  simp (disch := (apply LiteralReadAt.ofLive (held (by decide)) <;>
    exact separate (by decide) (by decide) (by decide))) only
      [CallerFrame, Eval.Retained, Verify.Saved, Verify.Inputs, keep]
  exact h

/-- The original saves and input fields survive the checked OP_DUP
and OP_HASH160 paths, both hash services and digest publication. -/
theorem Published.caller (published : Published flags hash signature key ptr address s
      call result ended)
    (h : AtHash flags m sig hash signature key ptr address s t u v)
    (writer : Writer hash signature key ptr address v back call)
    (sha : RipemdAt key call done ripemd)
    (ripe : RipemdFinished key scratch ripemd fin result) :
    CallerFrame flags s ended.mem := by
  have effects := writer.frame.extend (ripemd := ripemd) (result := result)
    sha.effects ripe.effects
  have writes := h.2.1.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have keep (a n) (span : Span live a n)
      (gap : DisjointRead (scratchAt (sp - 8)) 4104 a n)
      (frame : DisjointRead sp 1856 a n) (obj : DisjointRead (sp + 1984#64) 24 a n)
      (record : DisjointRead (sp + 2304#64) 40 a n) (status : DisjointRead (registers 9) 4 a n) :
      readLE ended.mem a n = readLE s.mem a n := by
    have child : DisjointRead low 136 a n := gap.storeField 3968 136 (by decide)
    have depth := Eval.Numeric.childGap h.1.lock.inputs.copy.depth child
    have away : DisjointRead sp 1848 a n := fun i hi => le_trans (by decide) (frame i hi)
    have dup := h.1.copy.effects a n (StackItems.prior _ (reserved.low span))
      (child.storeField 16 120 (by decide)) (frame.storeField 736 24 (by decide))
      (by rw [h.1.lock.call.2.2.2.2.2.1]; exact obj)
    rw [published.frame _ _ (reserved.low span) (gap.storeField 4096 8 (by decide))
        (frame.storeField 56 8 (by decide)) (obj.storeField 8 8 (by decide)),
      effects _ _ gap (frame.storeField 960 784 (by decide))
        (bufferAway (digestSpaceOnly h.space) span),
      writes.externalRead depth away, dup]
    exact h.1.lock.read h.1.run.entry.2.2.2.2.1 _ _ depth away record status
  obtain ⟨_, _, saved, inputs, witnessAt, header, _⟩ := h.1.lock.args
  refine ⟨h.1.lock.call, published.original.2.2.1.kept, ?_⟩
  simp (disch := first | exact held (by decide) |
    exact separate (by decide) (by decide) (by decide)) only [Verify.Saved, Verify.Inputs, keep]
  exact ⟨saved, inputs, witnessAt, header⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
