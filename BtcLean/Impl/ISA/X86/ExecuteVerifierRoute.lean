import BtcLean.Impl.ISA.X86.ExecuteObjectMove
import BtcLean.Impl.ISA.SignatureImages

/-!
  # The two x86-64 CHECKSIG calls after the interface test

  Checked claims:
  * A nil tag selects the local verifier as the receiver.
  * A non-nil tag saves the error and requests a txscript.Error object.
  * Each real CALL saves its own link at the same stack address.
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

/-- The verification setup passes the local result to sigVerifier.Verify
and pushes the actual +2331 link. -/
theorem callSigVerifier
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (write : UserSpan p.writable sp 8) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 2318, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64SigVerifierVerifyBase ∧
      t.mem = storeLE 8 m sp (btcdAMD64OpcodeCheckSigBase + 2331) ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = sp + 432) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨write, by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The failure branch saves the two error words before the allocation CALL. -/
def savedIssue (m : Memory) (sp tag obj : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 384) tag) (sp + 728) obj)
    sp (btcdAMD64OpcodeCheckSigBase + 2245)

/-- The failure branch pushes the return link, requests the pinned
script-error type and leaves the two error words in the outer frame. -/
theorem allocateIssue
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (write : UserSpan p.writable sp 736) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 2214, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewObjectBase ∧ t.mem = savedIssue m sp (r 7) (r 6) ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = btcdAMD64ScriptErrorTypeBase) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have tag := mapped.afterStore 8 (r 7) (safe.storeField 384 8 (by decide))
  x86_block tag
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have data := tag.afterStore 8 (r 6) (safe.storeField 728 8 (by decide))
  x86_block data
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  refine ⟨?_, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simpa using write.field 0 8 (by decide)

end BtcLean.Impl.ISA.X86.Execute
