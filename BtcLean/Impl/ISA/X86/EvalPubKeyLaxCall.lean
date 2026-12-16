import BtcLean.Impl.ISA.X86.EvalPubKeyShortCall

/-!
  # The x86-64 compact call with a possibly empty second INTEGER

  When the second field contains no bytes the context load moves
  to +761. Both branches call the same parser with the slot pair.

  Checked claims:
  * The second call receives a context, result and populated buffer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {sp fs obj : Word}

/-- The second compact call uses the populated pair of 32-byte integers. -/
theorem callMeasured {site : Word} (code : Mapped coreAMD64ParseDerLaxBase coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable coreAMD64ParseDerLaxBase coreAMD64ParseDerLax.size)
    (top : r 4 = sp) (src : r 13 = sp) (dest : r 12 = obj)
    (status : r 1 = 0)
    (path : site = coreAMD64ParseDerLaxBase + 848 ∨ site = coreAMD64ParseDerLaxBase + 761)
    (write : UserSpan p.writable (sp - 8) 8)
    (read : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase) :
    CheckedArrives p ⟨site, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64SecpParseCompactBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64ParseDerLaxBase + 782) ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = coreAMD64SecpContextBase ∧ t.regs 6 = obj ∧
      t.regs 2 = sp ∧ t.regs 3 = r 3 ∧ t.regs 5 = r 5 ∧ t.regs 12 = obj ∧
      t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  rcases path with rfl | rfl
  · exact callShort code ex top src dest status write read slot
  have fetch : Need (some p)
      (fun p => UserSpan p.executable coreAMD64ParseDerLaxBase coreAMD64ParseDerLax.size) :=
    Need.some.mpr ex
  x86_block code
  simp only [top, src, dest, BitVec.reduceAdd]
  rw [show coreAMD64ParseDerLaxBase + 7981280#64 = coreAMD64SecpContextSlotBase by decide]
  refine ⟨read, ?_⟩
  rw [slot]
  exact ⟨write, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, dest, src, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
