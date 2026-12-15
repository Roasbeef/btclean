import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.X86.ExecuteRemovalStart

/-!
  # The two slices for signature deletion

  Checked claims:
  * The linked base verifier loads the complete locking program and
    the original signature, including its method byte, before CALL.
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

/-- The base verifier passes the complete program and signature
slices to removeSignature and pushes the +69 return address. -/
theorem removalCall
    (mapped : Mapped btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify m)
    (ex : UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
    (write : UserSpan p.writable sp 8)
    (read : UserSpan p.readable (r 0) 112)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64BaseSigVerifierVerifyBase + 34, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64RemoveSignatureBase ∧
      t.regs 0 = readLE m (r 0 + 80) 8 ∧ t.regs 3 = readLE m (r 0 + 88) 8 ∧
      t.regs 1 = readLE m (r 0 + 96) 8 ∧ t.regs 7 = readLE m (r 0 + 8) 8 ∧
      t.regs 6 = readLE m (r 0 + 16) 8 ∧ t.regs 8 = readLE m (r 0 + 24) 8 ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = storeLE 8 m sp (btcdAMD64BaseSigVerifierVerifyBase + 69)) := by
  x86_block mapped
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  iterate 6 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨write, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
