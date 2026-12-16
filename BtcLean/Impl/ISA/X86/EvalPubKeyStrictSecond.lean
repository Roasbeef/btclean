import BtcLean.Impl.ISA.X86.EvalPubKeyStrictSlot
import BtcLean.Impl.ISA.X86.EvalPubKeyShortStart

/-!
  # The saved first-field overflow bit

  The second field has a positive encoded length even when its value
  is zero. Either measured start leads to the same scan.

  Checked claims:
  * The saved bit reflects the first measured significant length.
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
  {base fs data : Word} {first : Bool} {a : List UInt8} {off total z : Nat}

/-- The left INTEGER sets its pending overflow marker precisely
when the significant payload exceeds the slot width. -/
def strictMarker (n : Nat) : Word := if n ≤ 32 then 0 else 1

/-- The second INTEGER scan starts with the overflow marker set
by the measured first-field width. -/
theorem strictSecond {n : Nat} (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (count : r 6 ≠ 0) :
    CheckedArrives p ⟨base + strictEnd true n, r, f, m, fs⟩ (fun t =>
      t.pc = base + 350 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs = put r 1 (strictMarker n)) := by
  unfold strictEnd strictMarker
  split
  · exact startSecond code ex count
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  rw [show overflowSite true = 319 from rfl]
  x86_block code
  rw [ite_eq_left (by simpa using count)]
  exact ⟨(ex.2 350 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
