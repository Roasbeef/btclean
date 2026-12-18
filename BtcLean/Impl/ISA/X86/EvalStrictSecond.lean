import BtcLean.Impl.ISA.X86.EvalStrictConditions

/-!
  # The second strict INTEGER tag

  The address uses the first length and excludes the two
  tag-length pairs. The original second count remains in R8D.

  Checked claims:
  * A correct tag and nonzero length reach +197.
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

/-- The second tag is read at the first length plus four. Its
nonempty size is required for any payload read. -/
theorem secondTag (code : Mapped base coreAMD64IsValidSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64IsValidSignatureEncoding.size)
    (h : Bytes p m data sig) (room : a + 4 < sig.length) (src : r 0 = data)
    (zero : r 2 = 0) (count : r 7 = word a) (fit : a < 256) (second : r 8 = word b)
    (fits : b < 256) :
    CheckedArrives p ⟨base + 171, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if octet sig (a + 4) = 2 ∧ b ≠ 0 then 197 else 33) ∧
      t.mem = m ∧ t.fsBase = fs ∧ Kept r t.regs ∧ t.regs 2 = 0 ∧
      t.regs 0 = data ∧ t.regs 7 = word a ∧ t.regs 8 = word b ∧ t.regs 9 = r 9) := by
  obtain ⟨rd, val⟩ := h.atIndex _ room
  x86_block code
  simp only [src, count, second, zeroAdd, addZero]
  rw [show (4 : Word) = word 4 by rfl, countAdd (by omega)]
  refine ⟨rd, ?_⟩
  rw [val]
  rw [tagBits _ _ (small sig (a + 4)) fits]
  by_cases ok : octet sig (a + 4) = 2 ∧ b ≠ 0
  · rw [ite_eq_left ok, tagTest _ 0 (.inl rfl), ite_eq_right (by decide), ite_eq_left ok]
    exact ⟨(ex.2 197 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl⟩, zero, src, count, second, rfl⟩
  rw [ite_eq_right ok, tagTest _ 1 (.inr rfl), ite_eq_left (by decide), ite_eq_right ok]
  exact ⟨(ex.2 33 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl⟩, zero, src, count, second, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Strict
