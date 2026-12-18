import BtcLean.Impl.ISA.X86.EvalStrictBytes

/-!
  # The strict DER size limits on x86-64

  The predicate subtracts the two pointers before inspecting any
  byte. Unsigned comparison after subtracting nine excludes both
  short and long signatures.

  Checked claims:
  * The guarded local and the exact interval 9 through 73 determine the next PC.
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

/-- The helper saves its guard and enters the tag check exactly for
sizes from nine through 73, including the trailing method byte. -/
theorem beginCheck (code : Mapped base coreAMD64IsValidSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64IsValidSignatureEncoding.size)
    (top : r 4 = sp + 24) (src : r 7 = data) (last : r 6 = data + word n)
    (room : n ≤ 520) (tls : UserSpan p.readable (fs + 40) 8)
    (write : UserSpan p.writable (sp + 8) 8) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if 9 ≤ n ∧ n ≤ 73 then 64 else 33) ∧
      t.mem = storeLE 8 m (sp + 8) (readLE m (fs + 40) 8) ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 2 = 0 ∧
      t.regs 7 = data ∧ t.regs 6 = word n) := by
  x86_block code
  simp only [top, src, last, BitVec.add_sub_cancel, zeroAdd,
    show data + word n - data = word n by rw [BitVec.add_comm, BitVec.add_sub_cancel]]
  refine ⟨tls, write, ?_⟩
  have saved := code.afterStore 8 (readLE m (fs + 40) 8) (Payload.textAway write ex)
  x86_block saved
  have eq : (decide ((word n + -9).toNat < (64 : Word).toNat) ||
      (word n + -9 == 64)) = true ↔ 9 ≤ n ∧ n ≤ 73 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega)]
    rw [show (-9 : Word).toNat = 18446744073709551607 by decide,
      show (64 : Word).toNat = 64 by decide]
    omega
  simp only [zeroAdd, eq]
  by_cases fit : 9 ≤ n ∧ n ≤ 73
  · rw [ite_eq_left fit, ite_eq_left fit]
    exact ⟨(ex.2 64 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, src, rfl⟩
  rw [ite_eq_right fit, ite_eq_right fit]
  exact ⟨(ex.2 33 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, src, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Strict
