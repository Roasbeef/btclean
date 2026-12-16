import BtcLean.Impl.ISA.X86.EvalPubKeyCompact

/-!
  # A successful x86-64 lax DER parser return

  A successful second compact parse permits the checked parser
  epilogue to return success to the verifier.

  Checked claims:
  * The actual RET restores all saved registers and returns one.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word}

/-- A successful compact parse restores the saved verifier state and
returns one with the populated signature object intact. -/
theorem leaveParsed (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (top : r 4 = sp) (ok : (r 0).truncate 32 = 1) (read : UserSpan p.readable sp 128)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 72) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 120) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 782, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 120) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 128 ∧
      t.regs 0 = 1 ∧ t.regs 3 = readLE m (sp + 88) 8 ∧
      t.regs 5 = readLE m (sp + 96) 8 ∧ t.regs 12 = readLE m (sp + 104) 8 ∧
      t.regs 13 = readLE m (sp + 112) 8 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  simp only [ok, BitVec.reduceAdd]
  rw [ite_eq_left (by decide)]
  x86_block code
  simp only [top, BitVec.reduceAdd, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, BitVec.reduceAdd]
  iterate 5 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨valid, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
