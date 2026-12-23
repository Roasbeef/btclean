import BtcLean.Impl.ISA.RV64.VerifyZeroKeyStacked
import BtcLean.Impl.ISA.RV64.VerifyVectorAdvance

/-!
  # Rejoining the RV64 locking loop after the null-key digest

  Checked claims:
  * The depth test retains the original commitment bytes and caller state.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequenceFixture (imageIndex)

open VerifySequenceFixture (kept live)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (regs outside)
open VerifyWitness (low)

/-- A low read outside the stack-end word still has its old value
when the caller finishes releasing the digest temporary. -/
theorem EmptyStacked.read {p : Word} {n : Nat}
    (run : EmptyStacked ptr address array fresh signature key out t)
    (held : Span live p n) (stack : DisjointRead (sp + 64) 8 p n)
    (slot : DisjointRead (headers 4 + 48) 24 p n) :
    readLE t.mem p n = readLE out.mem p n := by
  obtain ⟨_, copied, back⟩ := run.1
  exact copied.priorRead back (keepLow held) stack slot

/-- The live interpreter code and multiplier can both be read
from their original mapped addresses after publication. -/
theorem EmptyStacked.mapped {base : Word} {image : Array (BitVec 8)}
    (run : EmptyStacked ptr address array fresh signature key out t)
    (held : Span live base image.size) (stack : DisjointRead (sp + 64) 8 base image.size)
    (slot : DisjointRead (headers 4 + 48) 24 base image.size)
    (mapped : Text.Mapped base image out.mem) : Text.Mapped base image t.mem := by
  intro i hi
  have fit : i + 1 ≤ image.size := hi
  have same := run.read (held.field i 1 fit) (stack.field i 1 fit) (slot.field i 1 fit)
  rw [readByte, readByte] at same
  apply Eq.trans _ (mapped i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable access)
open Tokenizer (word)

variable {r : Nat → Word}
open VerifySequenceFixture (kept live)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {w t : State}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages
variable {s a b out : State}
open Core.SequencePool (headers payload)
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All twenty-three unread script bytes survive the checked
stores and the concrete responses, including the commitment. -/
theorem EmptyStacked.restFrom (run : EmptyStacked ptr address array fresh signature key out t)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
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

/-- The stack check depends on the three active slots and empty
alternate stack. The caller's frame predicate and signature flag
word pass through unchanged. -/
theorem EmptyStacked.advanceFrom {flags : Word} {savedImage : Memory}
    {outer : (Nat → Word) → Memory → Prop}
    (run : EmptyStacked ptr address array fresh signature key out t)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (done : VectorHashed signature key ptr address array fresh out)
    (control : LoopData out.mem flags) (size : hash.length = 20)
    (saved : LoopRegs s.regs out.regs) (dst : r 10 = sp + 56) (scriptPtr : r 11 = 0x3000)
    (state : Eval.Payload.Sequence.Registers r (child sp) (0x10000 + 25) 1 s.regs)
    (exit : Eval.ExitFrame permissions savedImage s.mem coreRV64EvalScriptBase
      (child sp) 0x6028 0xc0ffee r)
    (stack : Eval.Payload.Sequence.Incoming permissions live s.mem r
      [(ptr, signature), (address, key), (fresh, key)] array 4)
    (baseVer : s.regs 21 = 0) (returned : outer r t.mem) :
    ∃ next, VectorContinued ptr address array hash signature key t next flags outer := by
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

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
