import BtcLean.Impl.ISA.X86.ExecuteLegacyCall

/-!
  # The legacy verifier frame before signature deletion

  Checked claims:
  * The linked guard admits the measured frame, saving both caller
    BP and the embedded receiver pointer before the slice loads.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The base method saves BP immediately below its link. It spills
the incoming receiver into the first argument slot above the link. -/
def removalSaved (m : Memory) (sp bp arg : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 160) bp) (sp + 176) arg

/-- The checked stack guard admits the real saves. The receiver,
thread, segment and zero vector remain available to the caller. -/
theorem removalStart
    (mapped : Mapped btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify m)
    (ex : UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
    (write : UserSpan p.writable sp 184)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (top : r 4 = sp + 168) :
    CheckedArrives p ⟨btcdAMD64BaseSigVerifierVerifyBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BaseSigVerifierVerifyBase + 34 ∧ t.regs 0 = r 0 ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 160 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = removalSaved m sp (r 5) (r 0)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 5) (safe.storeField 160 8 (by decide))
  x86_block saved
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
