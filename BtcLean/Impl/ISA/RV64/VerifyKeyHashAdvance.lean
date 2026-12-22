import BtcLean.Impl.ISA.RV64.VerifyKeyHashCallerReads

/-!
  # Advancing after OP_HASH160 on RV64

  Use the interpreter's own combined depth check. The new
  stack and the empty alternate stack give a total of three.

  Checked claims:
  * The resumed iteration still holds the base version and saved signature inputs.
  * The linked code advances to position two with the same two charges.
  * The next opcode is the direct push of the original commitment.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All twenty-three unread script bytes survive the checked
stores and the concrete responses, including the commitment. -/
theorem Stacked.restFrom (run : Stacked ptr address array fresh signature key out t)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    Core.ScriptRange t.mem (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172])) := by
  apply (origin.rest size).after
  intro i hi
  have fit : i + 1 ≤ 23 := by simp [size] at hi; omega
  have held : Span live (0x10000 + 2) 23 := kept (by decide)
  have gap : DisjointRead (sp + 64) 8 (0x10000 + 2) 23 := away (by decide)
  have slot : DisjointRead (headers 4 + 48) 24 (0x10000 + 2) 23 := away (by decide)
  have same := run.read (held.field i 1 fit) (gap.field i 1 fit) (slot.field i 1 fit)
  rw [readByte, readByte] at same
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The commitment remains unread in the original two-push case. -/
theorem Stacked.rest (run : Stacked ptr address array fresh signature key out t)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    Core.ScriptRange t.mem (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172])) :=
  run.restFrom origin.history size

/-- The depth test returns to the reader with the current
interpreter state, three occupied slots and the original suffix. -/
def Continued (ptr address array : Word) (hash signature key : List UInt8) (t w : State)
    (flags : Word := 0) (outer : (Nat → Word) → Memory → Prop := Caller) : Prop :=
  CheckedTrace permissions t w ∧ w.pc = coreRV64EvalScriptBase + 372 ∧
    w.mem = t.mem ∧ LoopData w.mem flags ∧
    Core.ScriptRange w.mem (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172])) ∧
    ∃ r, r 10 = sp + 56 ∧ r 11 = 0x3000 ∧
      Eval.Payload.Sequence.Registers r (child sp)
      (0x10000 + 25) 2 w.regs ∧
      Eval.Payload.Sequence.Inherited permissions live w.mem r
        [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)] array 4 ∧
      outer r w.mem ∧ w.regs 21 = 0

/-- The stack check depends on the three active slots and empty
alternate stack. The caller's frame predicate and signature flag
word pass through unchanged. -/
theorem Stacked.advanceFrom {flags : Word} {savedImage : Memory}
    {outer : (Nat → Word) → Memory → Prop}
    (run : Stacked ptr address array fresh signature key out t)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (done : Hashed signature key ptr address array fresh out)
    (control : LoopData out.mem flags) (size : hash.length = 20)
    (saved : LoopRegs s.regs out.regs) (dst : r 10 = sp + 56) (scriptPtr : r 11 = 0x3000)
    (state : Eval.Payload.Sequence.Registers r (child sp) (0x10000 + 25) 1 s.regs)
    (exit : Eval.ExitFrame permissions savedImage s.mem coreRV64EvalScriptBase
      (child sp) 0x6028 0xc0ffee r)
    (stack : Eval.Payload.Sequence.Inherited permissions live s.mem r
      [(ptr, signature), (address, key), (fresh, key)] array 4)
    (baseVer : s.regs 21 = 0) (returned : outer r t.mem) :
    ∃ next, Continued ptr address array hash signature key t next flags outer := by
  have data := run.control control
  have rest := run.restFrom origin size
  have inv := run.mapped (kept (by decide)) (away (by decide)) (away (by decide))
    (origin.inverse size)
  have image := run.mapped (kept (by decide +kernel)) (away (by decide +kernel))
    (away (by decide +kernel)) done.2.2.2.2.1
  obtain ⟨_, pc, loops, current, items⟩ := run
  have same := fun j hj => (loops j hj).trans (saved j hj)
  obtain ⟨⟨spEq, gp, tp, obj, script, err⟩, ver, idx, active, last⟩ := state
  have top := (same 2 (by decide)).trans spEq
  have head := (same 9 (by decide)).trans (obj.trans dst)
  have stop := (same 27 (by decide)).trans last
  obtain ⟨window, ex⟩ := Eval.executableWindow image exit.exec Eval.limitCode_eq
    (by decide) (by decide) (by decide +kernel)
  obtain ⟨w, path, next, mem, pos, fixed⟩ :=
    Eval.continueLoop (r := t.regs) (a := array) (b := 0) (n := 3) (k := 0) (pos := 1)
      window (top.symm ▸ exit.access) (top.symm ▸ exit.aligned)
      (by rw [head]; exact readable (by decide)) (by rw [head]; decide) inv
      (access (by decide)) (by rw [head]; exact current.1) (by rw [head]; exact current.2.1)
      (by rw [top]; exact data.2.2.2.1) (by rw [top]; exact data.2.2.2.2.1)
      (by decide) (by rw [top, data.2.1, stop]; exact rest.live)
      ((same 23 (by decide)).trans idx) (by decide) ex
  change CheckedTrace permissions ⟨coreRV64EvalScriptBase + 460, t.regs, t.mem⟩ w at path
  rw [← pc] at path
  refine ⟨w, path, next, mem, mem.symm ▸ data, mem.symm ▸ rest,
    r, dst, scriptPtr, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, pos, ?_, ?_⟩, ?_⟩
  · exact (fixed 2 (by decide)).trans top
  · exact (fixed 3 (by decide)).trans ((same 3 (by decide)).trans gp)
  · exact (fixed 4 (by decide)).trans ((same 4 (by decide)).trans tp)
  · exact (fixed 9 (by decide)).trans ((same 9 (by decide)).trans obj)
  · exact (fixed 18 (by decide)).trans ((same 18 (by decide)).trans script)
  · exact (fixed 19 (by decide)).trans ((same 19 (by decide)).trans err)
  · exact (fixed 22 (by decide)).trans ((same 22 (by decide)).trans ver)
  · exact (fixed 24 (by decide)).trans ((same 24 (by decide)).trans active)
  · exact (fixed 27 (by decide)).trans stop
  rw [mem]
  exact ⟨⟨by simp, by simp, dst.symm ▸ current, items,
    stack.position, stack.marker⟩, returned,
    (fixed 21 (by decide)).trans ((same 21 (by decide)).trans baseVer)⟩

/-- The real stack-depth check counts three items and an empty
alternate stack. It advances the position and retains the cursor,
the pending script, s5 and the signature inputs. -/
theorem Stacked.advance (run : Stacked ptr address array fresh signature key out t)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (done : Hashed signature key ptr address array fresh out)
    (control : LoopData out.mem) (size : hash.length = 20) :
    ∃ next, Continued ptr address array hash signature key t next := by
  have history := origin.history
  obtain ⟨_, prior, saved, frame⟩ := origin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    r, _, dst, state, exit, stack, scriptPtr, ⟨_, baseVer, _⟩, caller, _⟩ := prior
  have returned := (caller.change frame.caller).change run.caller
  exact run.advanceFrom history done control size saved dst scriptPtr state exit stack
    baseVer returned

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
