import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteMove

/-!
  # The retained-byte count before the RV64 copy loop

  The linked code updates the size before the first byte transfer.
  The initial iteration copies zero bytes and bypasses the loop.

  Checked claims:
  * The word-sized count becomes the old length plus the cursor difference.
  * The branch bypasses the byte loop exactly for a zero-width interval.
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

/-- The four-byte word after the local result holds its current size. -/
def deleteCount (m : Memory) (n : Nat) : Memory :=
  storeLE 4 m (deleteFrame + 100) (word n)

/-- The result count changes without writing outside its own field. -/
theorem deleteCount_frame (m : Memory) (n : Nat) :
    Framed m (deleteCount m n) (deleteFrame + 100) 4 :=
  fun _ _ gap => gap.read_store _ _

/-- Under the 25-byte result bound the stored four-byte count reads
back as the original length without truncation. -/
theorem deleteCount_value (m : Memory) (limit : n ≤ 25) :
    readLE (deleteCount m n) (deleteFrame + 100) 4 = word n := by
  rw [deleteCount, readStoredSize, (Spend.signatureWord (by omega : n ≤ 784)).1]

/-- The next range is empty exactly when its end equals its start. -/
theorem lockAt_same (limit : n ≤ 25) : lockAt (idx + n) = lockAt idx ↔ n = 0 := by
  rw [lockAt_add]
  by_cases eq : n = 0
  · subst n
    simp [word]
  exact iff_of_false (payloadDistinct _ (by omega) (by omega)) eq

/-- The real size update and cursor comparison enter the copy only
on a nonempty range, preserving its source, destination and length. -/
theorem updateDelete
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : CopyRegs r q idx len n removed)
    (count : readLE m (deleteFrame + 100) 4 = word len) (fit : len + n ≤ 25) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 164, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + (if n = 0 then 198 else 176) ∧
      DeleteRegs r t.regs (lockAt idx) (len + n) removed ∧
      t.regs 9 = resultAt len ∧ t.regs 18 = word n ∧ t.mem = deleteCount m (len + n)) := by
  obtain ⟨⟨⟨top, gp, tp, pat, obj⟩, pos, found, cap, _, stop, op⟩,
    cur, wide, low, endAt⟩ := regs
  have sum : word len + word n = word (len + n) := (BitVec.ofNat_add _ _).symm
  rv_window mapped ex
  rw [top, count, Tokenizer.extend_small (by omega : len < 2 ^ 31), low,
    sum, Tokenizer.extend_small (by omega : len + n < 2 ^ 31)]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as saved with [top]
  refine ⟨_, .refl, ?_, ⟨⟨top, gp, tp, pat, obj⟩, pos, found, cap, rfl, stop, op⟩,
    cur, wide, rfl⟩
  dsimp only
  simp only [endAt, pos, beq_iff_eq, lockAt_same (by omega : n ≤ 25)]
  split <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
