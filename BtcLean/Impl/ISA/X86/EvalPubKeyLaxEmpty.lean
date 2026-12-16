import BtcLean.Impl.ISA.X86.EvalPubKeyLaxScan
import BtcLean.Impl.ISA.X86.EvalPubKeyStrictSecond

/-!
  # The two x86-64 empty INTEGER branches

  An absent first payload enters the no-copy site. An absent
  second payload jumps to the compact call or directly to reset.

  Checked claims:
  * Empty branches keep the checked slot contents, caller words
    and measured first overflow marker without reading a payload byte.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (natOfBytes)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a b body : List UInt8}
  {off total z : Nat}

/-- An empty first INTEGER goes directly to the zero-width copy site. -/
theorem firstEmpty (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size) (count : r 2 = 0) :
    CheckedArrives p ⟨base + 271, r, f, m, fs⟩ (fun t =>
      t.pc = base + 699 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs = r) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  rw [ite_eq_right (by simp [count])]
  x86_block code
  exact ⟨(ex.2 699 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The already measured first width selects a compact call or a
reset when there is no second payload. -/
theorem secondEmpty {n : Nat} (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size) (count : r 6 = 0) :
    CheckedArrives p ⟨base + strictEnd true n, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if n ≤ 32 then 761 else 367) ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs = put r 1 (strictMarker n)) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  unfold strictEnd strictMarker
  split
  · rw [show slotEnd true = 750 from rfl]
    x86_block code
    rw [ite_eq_right (by simp [count])]
    exact ⟨(ex.2 761 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  rw [show overflowSite true = 319 from rfl]
  x86_block code
  rw [ite_eq_right (by simp [count])]
  x86_block code
  exact ⟨(ex.2 367 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
