import BtcLean.Impl.ISA.X86.EvalPubKeyStrictZero
import BtcLean.Impl.ISA.Core.SecpStrictFields

/-!
  # The oversize DER branch

  A count above 32 is recognized before either copy. The first
  field sets the marker and the second jumps to the reset block.

  Checked claims:
  * The charged access is to the significant head in the source.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Impl.ISA.Scan (Framed)
set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data off n : Word} {first : Bool}

/-- Oversize fields bypass the copy at different sites. -/
def overflowSite (first : Bool) : Word := if first then 319 else 367

/-- Each measured count chooses the copy or its overflow branch. -/
def strictSite (first : Bool) (n : Nat) : Word :=
  if n ≤ 32 then copySite first else overflowSite first

/-- The first significant byte and a count above 32 bypass the copy. -/
theorem scanOverflow (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data)
    (start : r (scanStart first) = off) (count : r (scanCount first) = n)
    (read : UserSpan p.readable (data + off) 1)
    (head : m (data + off) ≠ 0) (limit : 32 < n.toNat) :
    CheckedArrives p ⟨base + scanTest first, r, f, m, fs⟩ (fun t =>
      t.pc = base + overflowSite first ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs = r) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  cases first <;>
    simp only [overflowSite, scanTest, scanStart, scanCount,
      Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code
  all_goals
    simp only [start, src, BitVec.reduceAdd, zeroAdd, addZero]
    refine ⟨read, ?_⟩
    erw [Btcd.RiscV.readByte, ite_eq_right (nonzeroHead head)]
    x86_block code
    simp only [count, BitVec.reduceAdd]
    rw [ite_eq_right (by
      have h : ¬ (n.toNat < 32 ∨ n = 32) := by
        rintro (lt | eq)
        · omega
        rw [eq] at limit
        contradiction
      simpa using h)]
  · exact ⟨(ex.2 367 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  exact ⟨(ex.2 319 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
