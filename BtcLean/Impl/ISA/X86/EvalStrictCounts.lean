import BtcLean.Impl.ISA.X86.EvalStrictHeader

/-!
  # The strict INTEGER positions and length sum

  The first length determines the second length address.
  Its bound precedes any read at that address.

  Checked claims:
  * Both length bytes, their sum and the measured size select the next tag check.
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

/-- A bounded 32-bit offset calculation agrees with natural addition. -/
theorem countAdd {x y : Nat} (lt : x + y < 2 ^ 32) :
    ((word x + word y).truncate 32).zeroExtend 64 = word (x + y) := by
  rw [word, word, word, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

/-- Reading the second length is possible exactly when the checked first length fits. -/
theorem counts (code : Mapped base coreAMD64IsValidSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64IsValidSignatureEncoding.size)
    (h : Bytes p m data sig) (lo : 9 ≤ sig.length) (hi : sig.length ≤ 73)
    (src : r 0 = data) (size : r 6 = word sig.length) (zero : r 2 = 0) :
    let x := octet sig 3
    let y := octet sig (5 + x)
    CheckedArrives p ⟨base + 85, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if 5 + x < sig.length ∧ x + y + 7 = sig.length then 115 else 33) ∧
      t.mem = m ∧ t.fsBase = fs ∧ Kept r t.regs ∧ t.regs 2 = 0 ∧
      t.regs 0 = data ∧ t.regs 7 = word x ∧
      (5 + x < sig.length → t.regs 8 = word y ∧ t.regs 9 = word (x + 7))) := by
  dsimp only
  have xb := small sig 3
  have yb := small sig (5 + octet sig 3)
  obtain ⟨rd, val⟩ := h.atIndex 3 (by omega)
  rw [show word 3 = (3 : Word) by rfl] at rd val
  x86_block code
  simp only [src, size, zeroAdd, val]
  refine ⟨rd, ?_⟩
  rw [show (5 : Word) = word 5 by rfl, countAdd (by omega), Nat.add_comm (octet sig 3) 5]
  by_cases fit : 5 + octet sig 3 < sig.length
  case neg =>
    rw [ite_eq_left (by simp [word]; omega), ite_eq_right (fun g => fit g.1)]
    exact ⟨(ex.2 33 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl⟩, zero, src, rfl, fun yes => (fit yes).elim⟩
  rw [ite_eq_right (by simp [word]; omega)]
  obtain ⟨read, byte⟩ := h.atIndex _ fit
  x86_block code
  simp only [src, size, zeroAdd, addZero, byte]
  refine ⟨read, ?_⟩
  rw [show (7 : Word) = word 7 by rfl, countAdd (by omega), countAdd (by omega)]
  by_cases sum : octet sig 3 + octet sig (5 + octet sig 3) + 7 = sig.length
  · rw [ite_eq_right (by simp [word, ← BitVec.toNat_inj]; omega), ite_eq_left ⟨fit, sum⟩]
    exact ⟨(ex.2 115 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl⟩, zero, src, rfl, fun _ => ⟨rfl, rfl⟩⟩
  rw [ite_eq_left (by simp [word, ← BitVec.toNat_inj]; omega), ite_eq_right (fun g => sum g.2)]
  exact ⟨(ex.2 33 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl⟩, zero, src, rfl, fun _ => ⟨rfl, rfl⟩⟩

end BtcLean.Impl.ISA.X86.Eval.Strict
