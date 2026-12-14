import BtcLean.Impl.ISA.RV64.VerifyNopUnlock
import BtcLean.Impl.ISA.RV64.VerifyPositiveSpend
import BtcLean.Impl.ISA.Initial

/-!
  # Separating a retired token reader from the verifier's frames

  The second interpreter can reuse memory below its frame. To apply
  its entry lemmas we allow arbitrary contents there and retain the
  caller's original memory everywhere else.

  Checked claims:
  * A prefix that used the token reader factors into a change to
    the reader's private bytes and the usual verifier writes.
  * Reads protected during numeric evaluation also avoid that reader.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap : Memory} {sp low err a : Word} {n : Nat}

private theorem agree (same : ∀ i < n, heap (a + word i) = m (a + word i)) :
    readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have last : heap (a + BitVec.ofNat 64 k) = m (a + BitVec.ofNat 64 k) :=
      same k (by omega)
    rw [readLE, ih (fun i hi => same i (by omega)), last]
    rfl

private theorem outsideByte {base : Word} (h : 112 ≤ (a - base).toNat) :
    DisjointRead base 112 a 1 := by
  intro j hj
  have zero : j = 0 := by omega
  rw [zero]
  simpa using h

private theorem byteEq (eq : readLE heap a 1 = readLE m a 1) : heap a = m a := by
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- Prefix writes to the reader and the verifier can be viewed as a
change to the reader alone followed by ordinary verifier writes. -/
theorem splitReader
    (keep : ∀ a n, Outside sp err a n → DisjointRead (child sp + -112) 112 a n →
      readLE heap a n = readLE m a n) :
    ∃ prior, Scan.Framed m prior (child sp + -112) 112 ∧ Preserved sp err prior heap := by
  let base := child sp + -112
  let prior : Memory := fun x => if (x - base).toNat < 112 then heap x else m x
  refine ⟨prior, ?_, ?_⟩
  · intro a n apart
    apply agree
    intro i hi
    have h : ¬ (a + word i - base).toNat < 112 := Nat.not_lt.mpr (apart i hi)
    simp only [prior, ite_eq_right h]
  intro a n outside
  apply agree
  intro i hi
  unfold prior
  split
  · rfl
  next h =>
    have apart := outsideByte (base := base) (a := a + word i) (Nat.le_of_not_gt h)
    exact byteEq (keep _ _ (outside.field i 1 (by omega)) apart)

/-- The token reader fits in the upper 112 bytes of the numeric
serializer frame, so each protected read also avoids the reader. -/
theorem Protected.reader {live : Word → Prop} (safe : Protected live sp low err a n)
    (stack : child sp = low + 144) : DisjointRead (child sp + -112) 112 a n := by
  rw [stack, BitVec.add_assoc]
  exact safe.2.1.storeField 32 112 (by decide)

end BtcLean.Impl.ISA.RV64.Verify
