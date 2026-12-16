import BtcLean.Impl.ISA.X86.EvalPubKeyShortZero

/-!
  # The significant byte at the end of a DER padding scan

  The first nonzero byte is part of the integer, so neither scan
  advances its source on this branch. The remaining count supplies
  the subsequent right-aligned field copy.

  Checked claims:
  * Both loops leave the measured offset and length unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data off n : Word} {first : Bool}

/-- The two copies begin at distinct positions after their length checks. -/
def copySite (first : Bool) : Word := if first then 699 else 800

/-- The first significant byte and a count of at most 32 select the copy. -/
theorem scanEnd (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data)
    (start : r (scanStart first) = off) (count : r (scanCount first) = n)
    (read : UserSpan p.readable (data + off) 1)
    (head : m (data + off) ≠ 0) (limit : n.toNat ≤ 32) :
    CheckedArrives p ⟨base + scanTest first, r, f, m, fs⟩ (fun t =>
      t.pc = base + copySite first ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs = r) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  cases first <;>
    simp only [copySite, scanTest, scanStart, scanCount, Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code
  all_goals
    simp only [start, src, BitVec.reduceAdd, zeroAdd, addZero]
    refine ⟨read, ?_⟩
    erw [Btcd.RiscV.readByte, ite_eq_right (nonzeroHead head)]
    x86_block code
    simp only [count, BitVec.reduceAdd]
    rw [ite_eq_left (by
      have h : n.toNat < 32 ∨ n = 32 :=
        limit.lt_or_eq.imp_right (fun e => BitVec.eq_of_toNat_eq e)
      simpa using h)]
  · exact ⟨(ex.2 800 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  exact ⟨(ex.2 699 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
