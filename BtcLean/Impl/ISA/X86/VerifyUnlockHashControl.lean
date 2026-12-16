import BtcLean.Impl.ISA.X86.VerifyUnlockHashHistory

/-!
  # The x86-64 interpreter control state after HASH160

  Neither the reader nor the alternate stack belongs to the digest
  computation. The locking call's checked PC and stack argument
  identify the same interpreter as before both hash methods.

  Checked claims:
  * The original arguments, two charges and current cursor survive.
  * The same call still has its guard, end pointer and empty reader.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {u t entry pop : State} {r : Nat → Word}

/-- The locking interpreter retains the cursor for the 20-byte push and
its original stack, references, charges, reader and position. -/
def Control (r : Nat → Word) (pos : Word) (m : Memory) : Prop :=
  r 7 = sp + 1984#64 ∧ r 6 = registers 6 ∧
  Eval.ExitFrame permissions m coreAMD64EvalScriptBase sp 0x6000
      (coreAMD64VerifyScriptBase + 523) (registers 9) r ∧
  Eval.Dup.LoopData r m sp ∧
  readLE m (sp + 184#64) 8 = data + 2 ∧ readLE m (sp + 144#64) 8 = data + 25 ∧
  readLE m (sp + 160#64) 8 = r 7 ∧
  (readLE m (sp + 96#64) 4).truncate 32 = 0 ∧
  (readLE m (sp + 100#64) 4).truncate 32 = 2 ∧
  readLE m (sp + 108#64) 4 = pos ∧
  Core.Output.Header m (sp + 288#64) 0 0 0

/-- Preserving the interpreter fields and text keeps the loop
state at the same locking cursor and opcode count. -/
theorem Control.after {pos : Word} (ctrl : Control r pos m)
    (fx : Retained m heap)
    (code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript heap) :
    Control r pos heap := by
  obtain ⟨stack, arg, exit, fields, cursor, lastAt, main, depth, charged, atPos, empty⟩ := ctrl
  have same := fx.2
  refine ⟨stack, arg, fx.exit code exit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [Eval.Dup.LoopData, Eval.References, same]
    exact fields
  · exact (same _ _ (by decide) (by decide) (by decide)).trans cursor
  · exact (same _ _ (by decide) (by decide) (by decide)).trans lastAt
  · exact (same _ _ (by decide) (by decide) (by decide)).trans main
  · rw [same _ _ (by decide) (by decide) (by decide)]
    exact depth
  · rw [same _ _ (by decide) (by decide) (by decide)]
    exact charged
  · exact (same _ _ (by decide) (by decide) (by decide)).trans atPos
  simp (disch := decide) only [Core.Output.Header, BitVec.add_assoc, BitVec.reduceAdd, same]
  simpa only [Core.Output.Header, BitVec.add_assoc, BitVec.reduceAdd] using empty

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reached locking call supplies the original register pointer
and checked loop state after all four service responses. -/
theorem Writing.control
    (h : Writing sig hash signature key array ptr address fresh last ctor back call)
    (sha : RipemdAt key call done ripemd)
    (ripe : RipemdFinished key scratch ripemd fin result)
    (endAt : Hashed hash signature key array ptr address fresh call result) :
    ∃ r, result.regs 12 = r 6 ∧ Control r (readLE call.mem (sp + 108#64) 4) result.mem := by
  obtain ⟨old, v, t, u, req, dest, _, _, _, entered, request, _, resumed, mem, _, ready, _⟩ :=
    h.prior.prior
  obtain ⟨s, lock, _, state, _, _⟩ := entered
  obtain ⟨_, _, regs, exit, fields, cursor, lastAt, main, depth, charged, _, _, _, empty, _⟩ :=
    state
  have before := digestFrame request mem ready h.prior.path h.frame
  have fx := before.extend
    (ripemd := ripemd) (result := result) sha.effects ripe.effects
  obtain ⟨_, _, _, _, _, _, script, _⟩ := h.init
  refine ⟨s.regs, ?_, Control.after ?_ fx.retained endAt.code⟩
  · rw [endAt.saved.1, h.call.regs.1, script, h.prior.path.regs.2.1, ready.script,
      resumed.2.2.2.1 12 (by decide), request.saved.2.2.2.2, regs.2.2]
  refine ⟨lock.call.2.2.2.2.2.1, lock.call.2.2.2.2.2.2.1,
    exit, fields, cursor, lastAt, main, depth, charged, ?_, empty⟩
  exact (before.slot _ _ (by decide) (by decide)).symm

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
