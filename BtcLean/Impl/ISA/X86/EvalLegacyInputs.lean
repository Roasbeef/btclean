import BtcLean.Impl.ISA.X86.EvalLegacyCount
import BtcLean.Impl.ISA.X86.EvalLegacyLocals

/-!
  # The checked input count and base branch in x86-64 SignatureHash

  The vector endpoints in the selected transaction determine the
  input count. The linked comparison accepts every selected index.
  Signature version zero then takes the legacy path.

  Checked claims:
  * The input count is recovered from the two checked loads.
  * A valid index and base version reach the hash-type load at +120.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

variable {tx : Word} {i : Nat}

/-- The actual endpoint loads and comparison accept the selected
input index. The base version takes the fallthrough path to +120. -/
theorem inputs (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (arg : r 15 = tx) (idx : r 14 = word i)
    (inv : r 6 = 5675921253449092805) (version : r 1 = 0)
    (header : UserSpan p.readable tx 16)
    (gap : (readLE m (tx + 8) 8).toNat = (readLE m tx 8).toNat + 104 * n)
    (small : n ≤ 2 ^ 15) (valid : i < n) :
    CheckedArrives p ⟨base + 87, r, f, m, fs⟩ (fun t =>
      t.pc = base + 120 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = r 4 ∧ t.regs 15 = tx ∧ t.regs 14 = word i ∧ t.regs 3 = r 3 ∧
      t.regs 9 = r 9 ∧ t.regs 0 = word n ∧ t.regs 2 = r 2) := by
  have yes : (word i).toNat < (word n).toNat := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  x86_block code
  simp only [arg, idx, inv, addZero, zeroAdd, inputCount gap small, yes,
    decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨Spend.xSlot header (by decide), ?_, ?_⟩
  · simpa using header.field 0 8 (by decide)
  x86_block code
  simp only [version]
  exact ⟨(ex.2 120 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, arg, idx, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
