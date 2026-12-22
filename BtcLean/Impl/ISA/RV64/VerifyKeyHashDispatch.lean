import BtcLean.Impl.ISA.RV64.VerifyKeyHashCharge
import BtcLean.Impl.ISA.RV64.VerifyKeyHashReadOpcode

/-!
  # Dispatch the remaining counted operations in a key hash script

  Both final operations reuse the same reader without a new allocation.
  Each takes its own target from the pinned relative branch table.

  Checked claims:
  * A counted dispatch preserves the empty vector and every stack element.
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

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)

open Core.StackItems (Items)
variable {items : Items} {position count : Nat} {cursor : Word}
  {op : UInt8} {tail : List UInt8}

variable {ctx : LoopFrame}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A counted opcode in the enabled dispatch table transfers to its
linked handler with a single additional operation charged. -/
theorem Active.dispatch (state : Active hash items array position count cursor s ctx)
    (pc : s.pc = coreRV64EvalScriptBase + 400) (size : hash.length = 20)
    (ok : s.regs 10 = 1) (code : readLE s.mem (child sp + 204) 4 = word op.toNat)
    (empty : Core.Output.Header s.mem (child sp + 312) (reader 20) (reader 20) (reader 20 + 20))
    (high : 96 < op.toNat) (normal : op.toNat ≠ 171)
    (copy : Eval.CopiesOpcode op count) (limit : count ≤ 201)
    (rd : op.toNat - 79 ≤ 107 → DataAccess permissions.readable
      (coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4) :
    CheckedArrives permissions s (fun u =>
      u.pc = coreRV64EvalScriptBase + Eval.opcodeOffset op count ∧
      u.regs 11 = word op.toNat ∧ u.regs 12 = word op.toNat ∧
      readLE u.mem (child sp + 204) 4 = word op.toNat ∧
      Core.Output.Header u.mem (child sp + 312) (reader 20) (reader 20) (reader 20 + 20) ∧
      Active hash items array position (count + 1) cursor u ctx) := by
  obtain ⟨r, _, _, regs, ver, _, active, _⟩ := state.regs
  have top := regs.1
  have noData : (readLE s.mem (child sp + 320) 8 - readLE s.mem (child sp + 312) 8).toNat
      ≤ 520 := by
    have last := empty.2.1
    rw [BitVec.add_assoc] at last
    rw [empty.1, show readLE s.mem (child sp + 320) 8 = reader 20 from last]
    decide
  obtain ⟨image, ex⟩ := state.image.interpreter size
  obtain ⟨u, path, target, mem, op1, op2, keep⟩ :=
    Eval.dispatchOpcode (r := s.regs) (op := op) (count := count) image ex
      (by rw [top]; exact away (by decide +kernel)) (state.image.table size)
      (by rw [top]; exact away (by decide +kernel)) (fun _ _ => rd)
      (by rw [top]; exact readable (by decide))
      (by rw [top]; exact writable (by decide) (by decide))
      (by rw [top]; decide) ok ver active (top.symm ▸ noData) (top.symm ▸ code)
      (fun h => absurd h normal) (top.symm ▸ state.control.2.1)
      (top.symm ▸ state.control.2.2.1) limit
  rw [← pc] at path
  rw [top, ite_eq_left high] at mem
  have same : ∀ j, j ∉ [8, 11, 12, 13, 14, 15] → u.regs j = s.regs j :=
    fun j hj => keep j hj (fun h => absurd h normal)
  refine ⟨u, path, target, op1, op2 copy, ?_, ?_, state.charged path mem same⟩
  · rw [mem, Eval.charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact code
  have clear : DisjointRead (child sp + 72) 8 (child sp + 312) 24 := away (by decide)
  rw [mem]
  exact empty.after fun i hi => (clear.field i 8 hi).read_store _ _

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
