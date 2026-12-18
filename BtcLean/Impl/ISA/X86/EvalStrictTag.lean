import BtcLean.Impl.ISA.X86.EvalStrictConditions

/-!
  # The first strict INTEGER tag

  Two byte-sized conditions combine the tag and the nonzero
  length check. The reject path explicitly clears EDX.

  Checked claims:
  * The measured tag and length select +144 or the false exit.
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

/-- The first tag must be two and its length byte must be nonzero.
Both branches preserve the measured vector and the second count. -/
theorem firstTag (code : Mapped base coreAMD64IsValidSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64IsValidSignatureEncoding.size)
    (h : Bytes p m data sig) (lo : 9 ≤ sig.length) (src : r 0 = data)
    (zero : r 2 = 0) (count : r 7 = word a) (fit : a < 256) :
    CheckedArrives p ⟨base + 115, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if octet sig 2 = 2 ∧ a ≠ 0 then 144 else 33) ∧
      t.mem = m ∧ t.fsBase = fs ∧ Kept r t.regs ∧ t.regs 2 = 0 ∧
      t.regs 0 = data ∧ t.regs 7 = word a ∧ t.regs 8 = r 8 ∧ t.regs 9 = r 9) := by
  obtain ⟨rd, val⟩ := h.atIndex 2 (by omega)
  rw [show word 2 = (2 : Word) by rfl] at rd val
  x86_block code
  simp only [src, zeroAdd, val, count, zero]
  refine ⟨rd, ?_⟩
  rw [tagBits _ _ (small sig 2) fit]
  by_cases ok : octet sig 2 = 2 ∧ a ≠ 0
  · rw [ite_eq_left ok, ite_eq_left (by decide), ite_eq_left ok]
    exact ⟨(ex.2 144 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl⟩, rfl, src, count, rfl, rfl⟩
  rw [ite_eq_right ok, ite_eq_right (by decide), ite_eq_right ok]
  x86_block code
  exact ⟨(ex.2 33 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl⟩, rfl, src, count, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Strict
