import BtcLean.Impl.ISA.X86.EvalPubKeyStrictLong
import BtcLean.Impl.ISA.X86.EvalPubKeyStrictEmpty

/-!
  # Both copies with all strict field lengths

  The initialized slot stays intact for zero and overlong values.
  The other lengths use the existing checked alignment and copy proofs.

  Checked claims:
  * The copy preserves the next operands and supplies every byte
    of the slot for each measured length.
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

/-- A fitting field occupies its measured slot. A wider field
bypasses the stores and retains the initialized zeros. -/
def writtenDigits (a : List UInt8) : List UInt8 := if a.length ≤ 32 then a else []

/-- A strict copy ends at the next block or at the path that
handles an oversized significant part. -/
def strictEnd (first : Bool) (n : Nat) : Word :=
  if n ≤ 32 then slotEnd first else overflowSite first

/-- The selected site performs the exact measured copy for every
fitting payload. Both zero and oversized payloads perform no writes. -/
theorem strictSlot (first : Bool) (a : List UInt8) :
  ∀ {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
    {base sp fs data : Word} {off : Nat},
    Mapped base coreAMD64ParseDerLax m →
    UserSpan p.executable base coreAMD64ParseDerLax.size →
    r 5 = data → r (scanStart first) = word off → r (scanCount first) = word a.length →
    r 13 = sp → UserSpan p.readable (data + word off) a.length →
    UserSpan p.writable (slotBase first sp) 32 →
    FieldAt m (data + word off) a →
    FieldAt m (slotBase first sp) (List.replicate 32 0) →
    DisjointRead (slotBase first sp) 32 (data + word off) a.length →
    (0 < a.length ∧ a.length ≤ 32 → SlotAligned (slotBase first sp) a.length) →
    CheckedArrives p ⟨base + strictSite first a.length, r, f, m, fs⟩ (fun t =>
      t.pc = base + strictEnd first a.length ∧ t.fsBase = fs ∧
      Framed m t.mem (slotBase first sp) 32 ∧
      FieldAt t.mem (slotBase first sp) (compactField (writtenDigits a)) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = data ∧ t.regs 12 = r 12 ∧
      t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      (if first then t.regs 6 = r 6 ∧ t.regs 7 = r 7 else t.regs 1 = r 1)) := by
  intro p m f r base sp fs data off code ex src start count dst read write source zero gap align
  by_cases fits : a.length ≤ 32
  · simp only [strictSite, strictEnd, writtenDigits, ite_eq_left fits]
    by_cases positive : 0 < a.length
    · have small := And.intro positive fits
      exact CopiesSlot.all first small code ex src start count dst read write source zero gap
        (align small)
    have empty : a = [] := List.length_eq_zero_iff.mp (by omega)
    subst a
    exact emptySlot code ex src count dst zero
  simp only [strictSite, strictEnd, writtenDigits, ite_eq_right fits]
  cases first
  · exact ⟨(ex.2 367 (by decide +kernel)).1, _, .refl, rfl, rfl, fun _ _ _ => rfl, zero,
      rfl, src, rfl, dst, rfl, rfl, rfl⟩
  exact ⟨(ex.2 319 (by decide +kernel)).1, _, .refl, rfl, rfl, fun _ _ _ => rfl, zero,
    rfl, src, rfl, dst, rfl, rfl, And.intro rfl rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
