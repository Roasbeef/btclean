import BtcLean.Impl.ISA.X86.CheckSigGrowEnter
import BtcLean.Impl.ISA.X86.PieceTactic

/-!
  # Moving an inline script to its first heap block on x86-64

  The compiled copy of up to 28 bytes uses overlapping words. Its shape
  depends on the length, so the proof runs all 29 lengths.

  Checked claims:
  * The new block receives every byte of the object.
  * The code writes only the first bytes of that block.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs obj a : Word} {n c : Nat}

/-- From the return of malloc every byte of the object reaches the block. -/
private def Moved (p : Permissions) (m : Memory) (r : Nat → Word) (f : Flags) (fs obj a : Word)
    (n : Nat) : Prop :=
  CheckedArrives p ⟨grow + 128, r, f, m, fs⟩ (fun t => t.pc = grow + 173 ∧ t.fsBase = fs ∧
    (∀ j ∈ 0 :: 4 :: calleeSaved, t.regs j = r j) ∧
    PieceCopy m t.mem a obj n fun _ => True)

/-- The conditions for the copy. -/
private structure Ready (p : Permissions) (m : Memory) (r : Nat → Word) (obj a : Word)
    (n : Nat) : Prop where
  code : Linked p m
  block : r 0 = a
  source : r 3 = obj
  size : r 12 = word n
  nonzero : a ≠ 0
  read : UserSpan p.readable obj n
  write : UserSpan p.writable a n
  apart : DisjointRead a n obj n

/-- Run the copy for one constant length. -/
local macro "run_copy" : tactic => `(tactic| (
  intro ⟨code, block, source, size, nonzero, read, write, apart⟩
  have ex := (code .capacity).2
  replace code := (code .capacity).1
  simp only [Code.base, Code.image] at code ex
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  simp only [word] at size
  unfold Moved
  repeat first
    | refine ⟨?_, _, .refl, ?pc, ?_, ?_, ?_⟩
      case pc => with_reducible rfl
      · dsimp only; decide
      · rfl
      · simp [calleeSaved, put_apply]
      · piece_moves apart
    | x86_piece code ex read write 173 [block, live, size, source]))

private theorem moved7 (lt : n < 8) : Ready p m r obj a n → Moved p m r f fs obj a n := by
  interval_cases n <;> run_copy

private theorem moved13 (le : 8 ≤ n) (lt : n < 14) :
    Ready p m r obj a n → Moved p m r f fs obj a n := by
  interval_cases n <;> run_copy

private theorem moved19 (le : 14 ≤ n) (lt : n < 20) :
    Ready p m r obj a n → Moved p m r f fs obj a n := by
  interval_cases n <;> run_copy

private theorem moved24 (le : 20 ≤ n) (lt : n < 25) :
    Ready p m r obj a n → Moved p m r f fs obj a n := by
  interval_cases n <;> run_copy

private theorem moved28 (le : 25 ≤ n) (lt : n < 29) :
    Ready p m r obj a n → Moved p m r f fs obj a n := by
  interval_cases n <;> run_copy

/-- After malloc the object's bytes move to the new block. -/
theorem growCopy (code : Linked p m) (block : r 0 = a) (source : r 3 = obj)
    (size : r 12 = word n) (short : n ≤ 28) (nonzero : a ≠ 0)
    (read : UserSpan p.readable obj n) (write : UserSpan p.writable a n)
    (apart : DisjointRead a n obj n) :
    CheckedArrives p ⟨grow + 128, r, f, m, fs⟩ (fun t => t.pc = grow + 173 ∧ t.fsBase = fs ∧
      (∀ j ∈ 0 :: 4 :: calleeSaved, t.regs j = r j) ∧
      PieceCopy m t.mem a obj n fun _ => True) := by
  have ready : Ready p m r obj a n := ⟨code, block, source, size, nonzero, read, write, apart⟩
  rcases (by omega : n < 8 ∨ 8 ≤ n ∧ n < 14 ∨ 14 ≤ n ∧ n < 20 ∨ 20 ≤ n ∧ n < 25 ∨
    25 ≤ n ∧ n < 29) with h | h | h | h | h
  · exact moved7 h ready
  · exact moved13 h.1 h.2 ready
  · exact moved19 h.1 h.2 ready
  · exact moved24 h.1 h.2 ready
  · exact moved28 h.1 h.2 ready

end BtcLean.Impl.ISA.X86.CheckSig
