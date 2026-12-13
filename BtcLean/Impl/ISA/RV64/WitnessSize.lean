import BtcLean.Impl.ISA.RV64.WitnessHeader

/-!
  # RV64 witness length dispatch

  Inline scripts have at most 28 bytes. The external comparison
  subtracts 33 to check both endpoints at once.

  Checked claims:
  * Exactly lengths 4 through 42 reach a version byte load.
  * The candidate retains the right data address for its layout.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

/-- The candidate entry points read the inline bytes directly or
recover the original data pointer from external storage. -/
def Candidate (base sp guard data : Word) (r : Nat → Word) (m : Memory)
    (n : Nat) (p : Permissions) (t : State) : Prop :=
  t.mem = m ∧ Live r t.regs sp guard ∧ Args r t.regs ∧
    ((t.pc = base + 48 ∧ t.regs 10 = data ∧ t.regs 15 = data ∧ t.regs 14 = word n) ∨
      (t.pc = base + 132 ∧ readLE m (t.regs 10) 8 = data ∧
        DataAccess p.readable (t.regs 10) 8 ∧ t.regs 14 = Core.Count.sx (word (n + 29))))

/-- The two linked size tests select a candidate precisely between
four and forty-two bytes, independent of how the script is stored. -/
theorem checkLength {n : Nat}
    (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size)
    (live : Live r regs sp guard) (args : Args r regs)
    (arg : regs 10 = r 10) (access : DataAccess p.readable (r 10) 8)
    (layout : Storage m (r 10) data n) (bound : n < 2 ^ 31)
    (raw : regs 14 = Core.Count.sx (readLE m (r 10 + 28) 4)) :
    CheckedArrives p
      ⟨if (28 : Word).toNat < (regs 14).toNat then base + 90 else base + 42, regs, m⟩
      (if 4 ≤ n ∧ n ≤ 42 then Candidate base sp guard data r m n p
       else Miss base sp guard r m) := by
  rcases layout with ⟨size, high, address⟩ | ⟨size, address⟩
  · rw [size, Core.Count.sx, Tokenizer.extend_small bound] at raw
    have exactLen : (regs 14).toNat = n := by
      rw [raw, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    erw [exactLen, ite_eq_right (not_lt.mpr high)]
    rv_block mapped
    simp only [decide_eq_true_eq, exactLen, show (3 : Word).toNat = 3 by decide]
    by_cases small : n ≤ 3
    · rw [ite_eq_left small, ite_eq_right (by omega)]
      refine ⟨_, .refl, rfl, ?_, .inl rfl⟩
      simp (config := { decide := true }) only [Live, put_apply, ↓reduceIte]
      exact live
    rw [ite_eq_right small, ite_eq_left (by omega)]
    refine ⟨_, .refl, rfl, ?_, ?_, .inl ⟨rfl, arg.trans address, args.1.trans address, raw⟩⟩
    all_goals
      simp (config := { decide := true }) only [Args, Live, put_apply, ↓reduceIte]
      assumption
  · rw [size] at raw
    rw [raw, ite_eq_left (Core.Count.externalS bound).1]
    rv_block mapped
    rw [raw]
    simp only [decide_eq_true_eq, externalSize bound]
    by_cases ok : 4 ≤ n ∧ n ≤ 42
    · simp only [ok]
      refine ⟨_, .refl, rfl, ?_, ?_, .inr ⟨rfl, ?_, ?_, raw⟩⟩
      · simp (config := { decide := true }) only [Live, put_apply, ↓reduceIte]
        exact live
      · simp (config := { decide := true }) only [Args, put_apply, ↓reduceIte]
        exact args
      · simpa (config := { decide := true }) only [put_apply, ↓reduceIte, arg] using address
      · simpa (config := { decide := true }) only [put_apply, ↓reduceIte, arg] using access
    simp only [ok, ↓reduceIte]
    refine ⟨_, .refl, rfl, ?_, .inl rfl⟩
    simp (config := { decide := true }) only [Live, put_apply, ↓reduceIte]
    exact live

end BtcLean.Impl.ISA.RV64.Verify.Witness
