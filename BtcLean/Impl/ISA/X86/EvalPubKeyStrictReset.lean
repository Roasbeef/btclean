import BtcLean.Impl.ISA.X86.EvalPubKeyStrictSlot

/-!
  # Reaching the strict DER pair reset

  The reset can follow a failed compact reply or either measured
  width overflow. Only the first-width branch has a loaded context.

  Checked claims:
  * Both checked paths read the same measured context slot before
    executing the four reset stores.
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
  {base sp fs obj : Word}

/-- A failed compact range test enters the pair reset with the
original input and result pointers still in the saved registers. -/
theorem failedCompact (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (bad : (r 0).truncate 32 = 0) :
    CheckedArrives p ⟨base + 782, r, f, m, fs⟩ (fun t =>
      t.pc = base + 367 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs = r) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  simp only [bad, BitVec.reduceAdd]
  rw [ite_eq_right (by decide)]
  x86_block code
  exact ⟨(ex.2 367 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The common reset entry takes the static context from the
pinned and relocated slot. -/
theorem loadReset (code : Mapped coreAMD64ParseDerLaxBase coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable coreAMD64ParseDerLaxBase coreAMD64ParseDerLax.size)
    (read : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase) :
    CheckedArrives p ⟨coreAMD64ParseDerLaxBase + 367, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64ParseDerLaxBase + 374 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs = put r 7 coreAMD64SecpContextBase) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable coreAMD64ParseDerLaxBase coreAMD64ParseDerLax.size) :=
    Need.some.mpr ex
  x86_block code 374
  rw [show coreAMD64ParseDerLaxBase + (367#64 + (7#64 + 7980906)) =
    coreAMD64SecpContextSlotBase by decide, slot]
  exact ⟨read, (ex.2 374 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- If only the first field is too wide, the prior marker selects
the reset stores after the caller has already loaded the same context. -/
theorem markedReset (code : Mapped coreAMD64ParseDerLaxBase coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable coreAMD64ParseDerLaxBase coreAMD64ParseDerLax.size)
    (read : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase)
    (flag : r 1 = 1) :
    CheckedArrives p ⟨coreAMD64ParseDerLaxBase + 848, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64ParseDerLaxBase + 374 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 7 = coreAMD64SecpContextBase ∧ t.regs 4 = r 4 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable coreAMD64ParseDerLaxBase coreAMD64ParseDerLax.size) :=
    Need.some.mpr ex
  x86_block code
  simp only [flag, BitVec.reduceAdd]
  rw [show coreAMD64ParseDerLaxBase + 7981280#64 = coreAMD64SecpContextSlotBase by decide]
  refine ⟨read, ?_⟩
  rw [slot, ite_eq_left (by decide)]
  exact ⟨(ex.2 374 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
