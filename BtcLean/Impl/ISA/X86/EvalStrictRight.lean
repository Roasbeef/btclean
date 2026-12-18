import BtcLean.Impl.ISA.X86.EvalStrictPadding

/-!
  # Strict sign and padding of the second INTEGER

  The last branch reads the byte at the measured offset plus
  seven only for a field with at least two bytes.

  Checked claims:
  * The second padding rule supplies the final Boolean in EDX.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Strict

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data stop : Word} {sig : List UInt8} {a b n : Nat} {s t : State}

/-- The last INTEGER's sign and optional second byte determine the final
DER decision without any subsequent data reads. -/
theorem lastSign (code : Mapped base coreAMD64IsValidSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64IsValidSignatureEncoding.size)
    (h : Bytes p m data sig) (room : a + b + 7 = sig.length) (src : r 0 = data)
    (count : r 7 = word a) (fit : a < 256) (next : r 9 = word (a + 7))
    (second : r 8 = word b) (fits : b < 256) (pos : b ≠ 0) :
    let ok := octet sig (a + 6) < 128 ∧
      ¬(b > 1 ∧ octet sig (a + 6) = 0 ∧ octet sig (a + 7) < 128)
    CheckedArrives p ⟨base + 197, r, f, m, fs⟩ (fun t =>
      t.pc = base + 33 ∧ t.mem = m ∧ t.fsBase = fs ∧ Kept r t.regs ∧
      t.regs 2 = if ok then 1 else 0) := by
  dsimp only
  obtain ⟨rd, val⟩ := h.atIndex (a + 6) (by omega)
  x86_block code
  simp only [src, count, zeroAdd, addZero]
  rw [show (6 : Word) = word 6 by rfl, countAdd (by omega)]
  refine ⟨rd, ?_⟩
  rw [val]
  rw [(compareByte sig (a + 6)).1]
  by_cases neg : 128 ≤ octet sig (a + 6)
  · rw [ite_eq_left (by simpa using neg), ite_eq_right (by omega)]
    exact ⟨(ex.2 33 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl⟩, rfl⟩
  rw [ite_eq_right (by simpa using neg)]
  x86_block code
  rw [(compareByte sig (a + 6)).2]
  by_cases z : octet sig (a + 6) = 0
  · rw [ite_eq_right (by simp [z])]
    x86_block code
    rw [second, widen b fits]
    have cmp : (word b == (BitVec.truncate 32 (1 : Word)).zeroExtend 64) = decide (b = 1) := by
      apply Bool.eq_iff_iff.mpr
      simp [word, ←BitVec.toNat_inj]
      omega
    rw [cmp]
    by_cases one : b = 1
    · rw [ite_eq_left (by simpa using one), ite_eq_left (by omega)]
      x86_block code
      exact ⟨(ex.2 33 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
    rw [ite_eq_right (by simpa using one)]
    obtain ⟨rd7, val7⟩ := h.atIndex (a + 7) (by omega)
    x86_block code
    simp only [src, next, zeroAdd, addZero, val7]
    refine ⟨rd7, ?_⟩
    erw [leadingBit sig (a + 7)]
    refine ⟨(ex.2 33 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
    exact if_congr (by omega) rfl rfl
  rw [ite_eq_left (by simp [z]), ite_eq_left (by omega)]
  x86_block code
  exact ⟨(ex.2 33 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Strict
