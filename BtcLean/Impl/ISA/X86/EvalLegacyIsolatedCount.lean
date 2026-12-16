import BtcLean.Impl.ISA.X86.EvalLegacyModeCall

/-!
  # The x86-64 input count under ANYONECANPAY

  Checked claims:
  * The nonzero flag calls the count writer with one input.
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

/-- ANYONECANPAY writes a single input count before its outpoint. -/
theorem isolatedCount {tx : Word} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (arg : r 15 = tx) (top : r 4 = sp) (mask : r 5 = 128)
    (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + -6447504).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 262, r, f, m, fs⟩ (fun t =>
      t.pc = base + -6447504 ∧ t.fsBase = fs ∧ t.mem = storeLE 8 m (sp - 8) (base + 283) ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = tx ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13 ∧ t.regs 7 = r 13 ∧ t.regs 5 = 128 ∧ t.regs 6 = 1) := by
  x86_block code
  simp only [mask, ite_eq_right (show ¬(BitVec.zeroExtend 64
    (BitVec.truncate 32 (128 : Word)) == 0) = true by decide)]
  x86_block code
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, arg, rfl, rfl, rfl, rfl, mask, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
