import BtcLean.Impl.ISA.X86.EvalLegacyAllCount
import BtcLean.Impl.ISA.X86.ImulR12d

/-!
  # The output count in ordinary legacy signing

  The stored method skips NONE and SINGLE. The vector boundary
  difference is a multiple of 40, so a shift and the low 32 bits of
  the linked product determine the complete output count.

  Checked claims:
  * The count fits R12D at every length permitted by the layout.
  * The checked call supplies that count and links back to +1929.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The 32-bit product after division by eight recovers the exact
number of 40-byte output entries. -/
theorem lowOutputCount {n : Nat} {a b : Word} (gap : b.toNat = a.toNat + 40 * n)
    (small : n ≤ 2 ^ 17) :
    ((((b - a).sshiftRight 3).truncate 32 * 0xcccccccd).zeroExtend 64) = word n := by
  have low := congrArg (BitVec.setWidth 32) (outputCount gap small)
  rw [BitVec.setWidth_mul _ _ (by decide)] at low
  change (((b - a).sshiftRight 3).truncate 32 * 0xcccccccd) = (word n).truncate 32 at low
  rw [low]
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.truncate,
    BitVec.zeroExtend]
  omega

/-- The saved method one selects both output pointers and reaches the
linked count writer with R12 and RSI equal to the number of outputs. -/
theorem allOutputs {tx : Word} {n : Nat} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (arg : r 15 = tx) (top : r 4 = sp) (mode : (readLE m (sp + 68) 4).truncate 32 = 1)
    (read : UserSpan p.readable (sp + 68) 4) (header : UserSpan p.readable tx 40)
    (link : UserSpan p.writable (sp - 8) 8) (user : (base + -6447504).toNat < 2 ^ 47)
    (gap : (readLE m (tx + 32) 8).toNat = (readLE m (tx + 24) 8).toNat + 40 * n)
    (small : n ≤ 2 ^ 17) :
    CheckedArrives p ⟨base + 960, r, f, m, fs⟩ (fun t =>
      t.pc = base + -6447504 ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (base + 1929) ∧ t.regs 4 = sp - 8 ∧
      t.regs 15 = tx ∧ t.regs 13 = r 13 ∧ t.regs 7 = r 13 ∧
      t.regs 12 = word n ∧ t.regs 6 = word n) := by
  x86_block code
  simp (config := { decide := true }) only [top, zeroAdd, mode, ↓reduceIte]
  refine ⟨read, ?_⟩
  x86_block code
  simp (config := { decide := true }) only [top, zeroAdd, mode, ↓reduceIte]
  refine ⟨read, ?_⟩
  x86_block code
  simp only [arg, top, zeroAdd]
  refine ⟨Spend.xSlot header (by decide), Spend.xSlot header (by decide),
    link, user, _, .refl, rfl, rfl, rfl, rfl, arg, rfl, rfl, lowOutputCount gap small, ?_⟩
  refine Eq.trans (congrArg (fun x : Word => (x.truncate 32).zeroExtend 64)
    (lowOutputCount gap small)) ?_
  change ((word n).truncate 32).zeroExtend 64 = word n
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.truncate,
    BitVec.zeroExtend]
  omega

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
