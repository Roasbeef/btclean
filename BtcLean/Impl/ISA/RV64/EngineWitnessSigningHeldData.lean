import BtcLean.Impl.ISA.RV64.EngineWitnessSigningHeld

/-!
  # Reads across the result allocation and writer setup

  Checked claims:
  * The active transaction and the saved method do not change.
  * The four-byte and 25-byte programs retain their original memory.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {x : Word} {n : Nat} {y z w : State} {h bytes : List UInt8}

/-- The caller's working message and saved method are outside the
two stack regions and below the result array. -/
theorem SigningHeld.read (held : SigningHeld m heap)
    (field : ((signingSP + 72).toNat ≤ x.toNat ∧ x.toNat + n ≤ (signingSP + 136).toNat) ∨
      ((signingSP + 240).toNat ≤ x.toNat ∧ x.toNat + n ≤ singlePtr.toNat)) :
    readLE heap x n = readLE m x n := by
  have lo : (0x7000 : Word).toNat + (signingSP.toNat - 0x7000 + 72) =
      (signingSP + 72).toNat := by decide
  have hi : (signingSP + 136).toNat + 104 = (signingSP + 240).toNat := by decide
  have start : (signingSP + 72).toNat ≤ (signingSP + 240).toNat := by decide
  have last : (signingSP + 136).toNat ≤ singlePtr.toNat := by decide
  exact held x n (separate (by decide) (by omega) (.inl (by omega)))
    (separate (by decide) (by omega) (by omega))
    (separate (by decide) (by omega) (.inr (by omega)))

/-- The working header retains both effective slices, their capacities
and the two independent four-byte words at its ends. -/
theorem SigningHeld.header (held : SigningHeld m heap)
    (fields : SigningView body i method m) :
    SigningView body i method heap := by
  obtain ⟨v, inRows, room, outRows, cap, lock⟩ := fields
  constructor
  all_goals
    simp (disch := decide) only [TxCopy.SigningSlice, TxCopy.OutputSlice, held.read]
  exacts [v, inRows, room, outRows, cap, lock]

/-- Both possible program locations are above the stack and before
the fresh result. Reads use only the measured length. -/
theorem SigningHeld.program (held : SigningHeld w.mem heap)
    (copied : CloneCopied body i method ptr code c y z)
    (ready : SigningReady body i method ptr code.length z w)
    (store : ptr = (if bytes = h then deletionPtr else 0x9000))
    (fit : code.length ≤ 25) (k : Nat) (hk : k < code.length) :
    heap (ptr + word k) = code[k].toBitVec := by
  have atPtr : (signingSP + 240).toNat ≤ ptr.toNat := by rw [store]; split <;> decide
  have hi : ptr.toNat + code.length ≤ singlePtr.toNat := by
    rw [store]
    split <;> exact (Nat.add_le_add_left fit _).trans (by decide)
  have width : (word k).toNat = k := Nat.mod_eq_of_lt (by omega)
  have pos : (ptr + word k).toNat = ptr.toNat + (word k).toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have eq := held.read (x := ptr + word k) (n := 1) (.inr (by omega))
  rw [readByte, readByte] at eq
  have same : heap (ptr + word k) = w.mem (ptr + word k) := by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  exact same.trans (ready.program copied store fit k hk)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
