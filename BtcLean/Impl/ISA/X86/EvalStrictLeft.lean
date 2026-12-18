import BtcLean.Impl.ISA.X86.EvalStrictPadding

/-!
  # Sign and minimal padding of the first INTEGER

  The nonempty first field begins four bytes into the signature.
  A zero prefix on a multiple-byte field triggers one extra load.

  Checked claims:
  * The two sign checks and count test agree with the first DER padding rules.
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

/-- The measured sign and optional next byte select the second INTEGER
only for a nonnegative and minimally encoded first field. -/
theorem firstSign (code : Mapped base coreAMD64IsValidSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64IsValidSignatureEncoding.size)
    (h : Bytes p m data sig) (lo : 9 ≤ sig.length) (src : r 0 = data)
    (zero : r 2 = 0) (count : r 7 = word a) (fit : a < 256) (pos : a ≠ 0) :
    let ok := octet sig 4 < 128 ∧ ¬(a > 1 ∧ octet sig 4 = 0 ∧ octet sig 5 < 128)
    CheckedArrives p ⟨base + 144, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if ok then 171 else 33) ∧
      t.mem = m ∧ t.fsBase = fs ∧ Kept r t.regs ∧ t.regs 2 = 0 ∧
      t.regs 0 = data ∧ t.regs 7 = word a ∧ t.regs 8 = r 8 ∧ t.regs 9 = r 9) := by
  dsimp only
  obtain ⟨rd, val⟩ := h.atIndex 4 (by omega)
  rw [show word 4 = (4 : Word) by rfl] at rd val
  x86_block code
  simp only [src, zeroAdd, val]
  refine ⟨rd, ?_⟩
  rw [(testByte sig 4).1]
  by_cases neg : 128 ≤ octet sig 4
  · rw [ite_eq_left (by simpa using neg), ite_eq_right (by omega)]
    exact ⟨(ex.2 33 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl⟩, zero, src, count, rfl, rfl⟩
  rw [ite_eq_right (by simpa using neg)]
  x86_block code
  rw [count, widen a fit]
  have cmp : (word a == (BitVec.truncate 32 (1 : Word)).zeroExtend 64) = decide (a = 1) := by
    apply Bool.eq_iff_iff.mpr
    simp [word, ←BitVec.toNat_inj]
    omega
  rw [cmp]
  by_cases one : a = 1
  · rw [ite_eq_left (by simpa using one), ite_eq_left (by omega)]
    exact ⟨(ex.2 171 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl⟩, zero, src, count, rfl, rfl⟩
  rw [ite_eq_right (by simpa using one)]
  x86_block code
  rw [(testByte sig 4).2]
  by_cases z : octet sig 4 = 0
  · rw [ite_eq_right (by simp [z])]
    obtain ⟨rd5, val5⟩ := h.atIndex 5 (by omega)
    rw [show word 5 = (5 : Word) by rfl] at rd5 val5
    x86_block code
    simp only [src, zeroAdd, val5]
    refine ⟨rd5, ?_⟩
    rw [(compareByte sig 5).1]
    by_cases hi : 128 ≤ octet sig 5
    · rw [ite_eq_right (by simp [hi]), ite_eq_left (by omega)]
      exact ⟨(ex.2 171 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
        ⟨rfl, rfl, rfl⟩, zero, src, count, rfl, rfl⟩
    rw [ite_eq_left (by simp [hi]), ite_eq_right (by omega)]
    exact ⟨(ex.2 33 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl⟩, zero, src, count, rfl, rfl⟩
  rw [ite_eq_left (by simp [z]), ite_eq_left (by omega)]
  exact ⟨(ex.2 171 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl⟩, zero, src, count, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Strict
