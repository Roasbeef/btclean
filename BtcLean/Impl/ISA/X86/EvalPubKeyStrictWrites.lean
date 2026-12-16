import BtcLean.Impl.ISA.X86.EvalPubKeyStrictSlot
import BtcLean.Impl.ISA.X86.EvalPubKeyCompact

/-!
  # The x86-64 compact reset request

  The same 64-byte compact input buffer is cleared and submitted
  again. The reset has a distinct called link.

  Checked claims:
  * All four aligned writes fit. The following CALL pushes the
    actual return link and enters the pinned compact parser.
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

/-- All four aligned stores clear the entire compact pair after a
detected overflow without changing the saved result pointer. -/
theorem resetInput (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (top : r 4 = sp) (ptr : r 13 = sp)
    (write : UserSpan p.writable sp 64)
    (a0 : sp.toNat % 16 = 0) (a1 : (sp + 16).toNat % 16 = 0)
    (a2 : (sp + 32).toNat % 16 = 0) (a3 : (sp + 48).toNat % 16 = 0) :
    CheckedArrives p ⟨base + 374, r, f, m, fs⟩ (fun t =>
      t.pc = base + 403 ∧ t.fsBase = fs ∧ t.mem = cleared m sp ∧ t.regs 4 = sp ∧
      t.regs 2 = sp ∧ t.regs 3 = r 3 ∧ t.regs 6 = r 12 ∧ t.regs 7 = r 7 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13) := by
  have first : UserSpan p.writable sp 16 := by simpa using write.field 0 16 (by decide)
  have safe := Payload.textAway write ex
  x86_block code
  simp only [top, zeroAdd, addZero, a0, true_and]
  refine ⟨first, ?_⟩
  have low : DisjointRead sp 8 base coreAMD64ParseDerLax.size :=
    fun j hj => (by decide : 8 ≤ 64).trans (safe j hj)
  have a := (code.afterStore 8 0 low).afterStore 8 0 (safe.storeField 8 8 (by decide))
  x86_block a
  simp only [top, zeroAdd, a1, true_and]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have b := (a.afterStore 8 0 (safe.storeField 16 8 (by decide))).afterStore 8 0
    (safe.storeField 24 8 (by decide))
  x86_block b
  simp only [top, zeroAdd, a2, true_and]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have c := (b.afterStore 8 0 (safe.storeField 32 8 (by decide))).afterStore 8 0
    (safe.storeField 40 8 (by decide))
  x86_block c
  simp only [top, zeroAdd, a3, true_and]
  exact ⟨Spend.xSlot write (by decide), (ex.2 403 (by decide +kernel)).1,
    _, .refl, rfl, rfl, rfl, top, ptr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The reset request enters the actual compact parser with its
own return link at offset 408. -/
theorem callReset (code : Mapped coreAMD64ParseDerLaxBase coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable coreAMD64ParseDerLaxBase coreAMD64ParseDerLax.size)
    (write : UserSpan p.writable (r 4 - 8) 8) :
    CheckedArrives p ⟨coreAMD64ParseDerLaxBase + 403, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64SecpParseCompactBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (r 4 - 8) (coreAMD64ParseDerLaxBase + 408) ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧
      t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13) := by
  x86_block code
  exact ⟨write, by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
