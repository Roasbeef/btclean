import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteMatch

/-!
  # Branching on a complete RV64 signature pattern

  The size test discharges the end cursor and every pattern too long to
  fit. The remaining cases use the checked byte loop on the full pattern.

  Checked claims:
  * Every trial at an opcode boundary selects exactly the independent result.
  * The one-past-end trial reaches the reader without loading either range.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

/-- All comparison attempts start at one of five token boundaries or
at the end of the locking script. -/
def DeleteCursor (idx : Nat) : Prop := idx ∈ [0, 1, 2, 23, 24, 25]

/-- Each of the six positions is within or just past the locking bytes. -/
theorem DeleteCursor.bound (cursor : DeleteCursor idx) : idx ≤ 25 := by
  simp only [DeleteCursor, List.mem_cons, List.not_mem_nil, or_false] at cursor
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Comparing at an actual token start or the end returns with unchanged
memory. The only possible match is at the third token and requires
equality of the complete signature and the committed hash. -/
theorem DeleteView.test (view : DeleteView hash signature kept data r idx s.mem)
    (site : s.pc = coreRV64FindAndDeleteBase + 198)
    (regs : DeleteRegs r s.regs (lockAt idx) kept.length removed)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (cursor : DeleteCursor idx) :
    CheckedArrives permissions s (fun t =>
      Tested hash signature idx t ∧ Remaining r t.regs idx kept.length removed ∧
      t.mem = s.mem) := by
  have code := view.inputs.image.mapped size (imageIndex coreRV64FindAndDeleteBase)
    rfl (by decide +kernel)
  have ex := executable .findAndDelete (by decide +kernel)
  obtain ⟨pos, limit, count, _⟩ := view.inputs.size
  obtain ⟨a, start, pc, remain, pattern, mem⟩ :=
    deleteLengths code ex regs view.locals count limit cursor.bound
  rw [← site] at start
  obtain ⟨u, room, branch, same, heap⟩ :=
    deleteRoom (start.mapped code ex.2) ex remain pattern limit
  rw [← pc] at room
  have path : CheckedTrace permissions s u := start.trans room
  have contents := heap.trans mem
  rw [← same] at remain pattern
  by_cases fit : (Script.pushEncoding signature).length ≤ 25 - idx
  case neg =>
    have miss : ¬(idx = 2 ∧ signature = hash) := by
      rintro ⟨rfl, rfl⟩
      rw [patternSame size] at fit
      omega
    rw [ite_eq_right fit] at branch
    exact ⟨u, path, by rwa [Tested, ite_eq_right miss], remain, contents⟩
  rw [ite_eq_left fit] at branch
  obtain ⟨v, setup, atBytes, noWrite⟩ :=
    beginBytes (path.mapped code ex.2) ex remain pattern pos fit
  rw [← branch] at setup
  have nonEnd : idx ∈ [0, 1, 2, 23, 24] := by
    simp only [DeleteCursor, List.mem_cons, List.not_mem_nil, or_false] at cursor ⊢
    omega
  have src : idx + (Script.pushEncoding signature).length ≤ 25 := by omega
  obtain ⟨t, loop, result, saved, back⟩ :=
    atBytes.test ((noWrite.trans contents).symm ▸ view.inputs) size bound nonEnd src
  exact ⟨t, path.trans (setup.trans loop), result, saved, back.trans (noWrite.trans contents)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
