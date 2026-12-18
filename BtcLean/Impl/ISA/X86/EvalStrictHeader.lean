import BtcLean.Impl.ISA.X86.EvalStrictSize

/-!
  # The x86-64 strict SEQUENCE header

  After the length check, the tag and total payload count must
  agree with the measured signature including its method.

  Checked claims:
  * The two header tests reach the first length load or the false epilogue.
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

/-- Comparing byte operands uses the upper eight bits of the model word. -/
theorem sameByte {x y : Nat} (x₈ : x < 256) (y₈ : y < 256) :
    (word x <<< 56 == word y <<< 56) = true ↔ x = y := by
  rw [beq_iff_eq, ← BitVec.toNat_inj]
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The total size and first two bytes choose the length load or false. -/
theorem header (code : Mapped base coreAMD64IsValidSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64IsValidSignatureEncoding.size)
    (h : Bytes p m data sig) (lo : 9 ≤ sig.length) (hi : sig.length ≤ 73)
    (src : r 7 = data) (size : r 6 = word sig.length) (zero : r 2 = 0) :
    CheckedArrives p ⟨base + 64, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if octet sig 0 = 48 ∧ octet sig 1 = sig.length - 3 then 85 else 33) ∧
      t.mem = m ∧ t.fsBase = fs ∧ Kept r t.regs ∧ t.regs 2 = 0 ∧
      t.regs 0 = data ∧ t.regs 6 = word sig.length) := by
  obtain ⟨rd, val⟩ := h.atIndex 0 (by omega)
  rw [show word 0 = 0#64 by rfl, BitVec.add_zero] at rd val
  x86_block code
  simp only [src, zeroAdd, addZero, val]
  refine ⟨rd, ?_⟩
  have byte := sameByte (small sig 0) (show 48 < 256 by decide)
  have neg : (!(word (octet sig 0) <<< 56 == (48#8).zeroExtend 64 <<< 56)) = true ↔
      octet sig 0 ≠ 48 := by
    rw [show (48#8).zeroExtend 64 = word 48 by rfl, Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr byte
  by_cases tag : octet sig 0 = 48
  case neg =>
    rw [ite_eq_left (by exact neg.mpr tag), ite_eq_right (fun yes => tag yes.1)]
    exact ⟨(ex.2 33 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl⟩, zero, rfl, size⟩
  rw [ite_eq_right (by exact fun no => neg.mp no tag)]
  obtain ⟨rd1, val1⟩ := h.atIndex 1 (by omega)
  rw [show word 1 = (1 : Word) by rfl] at rd1 val1
  x86_block code
  simp only [src, size, zeroAdd, val1]
  refine ⟨rd1, ?_⟩
  have total : (!(word (octet sig 1) == word sig.length + -3)) = true ↔
      octet sig 1 ≠ sig.length - 3 := by
    have x := small sig 1
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    apply not_congr
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_add, show (-3 : Word).toNat =
      18446744073709551613 by decide]
    simp only [word, BitVec.toNat_ofNat]
    omega
  by_cases good : octet sig 1 = sig.length - 3
  · rw [ite_eq_right (fun wrong => total.mp wrong good), ite_eq_left ⟨tag, good⟩]
    exact ⟨(ex.2 85 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl⟩, zero, rfl, size⟩
  rw [ite_eq_left (total.mpr good), ite_eq_right (fun yes => good yes.2)]
  exact ⟨(ex.2 33 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl⟩, zero, rfl, size⟩

end BtcLean.Impl.ISA.X86.Eval.Strict
