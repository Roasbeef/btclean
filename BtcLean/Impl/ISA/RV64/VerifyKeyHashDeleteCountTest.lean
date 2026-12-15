import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteScanReach

/-!
  # The RV64 deletion count branch

  When the script is unchanged the scanner bypasses publication. A
  single match leaves four inline bytes and a zero-length suffix.

  Checked claims:
  * deleteUnchanged reaches the epilogue without writing.
  * deleteTail prepares the zero-count terminal move on the match path.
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

open BtcLean.Impl.ISA.SpendImages

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}


/-- The link frame, global registers and number of deletions are
live until the routine restores its callee-saved registers. -/
def CountRegs (r q : Nat → Word) (removed : Nat) : Prop :=
  q 2 = deleteFrame ∧ q 3 = r 3 ∧ q 4 = r 4 ∧ q 19 = word removed

/-- With no deletion the 25-byte result is inline and the epilogue
is reached without modifying the caller's script. -/
theorem deleteUnchanged
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : DeleteRegs r q (lockAt 25) 25 0) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 536, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 772 ∧ CountRegs r t.regs 0 ∧ t.mem = m) := by
  obtain ⟨⟨top, gp, tp, _, _⟩, _, count, _, len, _⟩ := regs
  rv_window mapped ex
  rw [count, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [len]
  exact ⟨_, .refl, rfl, ⟨top, gp, tp, count⟩, rfl⟩

/-- The final insertion retains the input end, the start of the
locking object and the empty range left after the last token. -/
def TailRegs (r q : Nat → Word) : Prop :=
  CountRegs r q 1 ∧ q 8 = lockAt 25 ∧ q 18 = 0 ∧
  q 23 = checkFrame + 81 ∧ q 24 = checkFrame + 56

/-- The only possible deletion leaves four bytes, so the final
insertion moves zero bytes from the end of the result to itself. -/
theorem deleteTail
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : DeleteRegs r q (lockAt 25) 4 1) (tail : q 18 = 0) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 536, q, m⟩ (fun t =>
      t.pc = coreRV64MemmovePLTBase ∧ t.regs 1 = coreRV64FindAndDeleteBase + 592 ∧
      TailRegs r t.regs ∧ t.regs 10 = resultAt 4 ∧ t.regs 11 = resultAt 4 ∧
      t.regs 12 = 0 ∧ t.mem = m) := by
  obtain ⟨⟨top, gp, tp, _, obj⟩, pos, count, _, len, stop, _⟩ := regs
  rv_window mapped ex
  rw [count, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [len, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [len, tail, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [top, len, tail]
  exact ⟨_, .refl, rfl, rfl, ⟨⟨top, gp, tp, count⟩, pos, tail, stop, obj⟩,
    rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
