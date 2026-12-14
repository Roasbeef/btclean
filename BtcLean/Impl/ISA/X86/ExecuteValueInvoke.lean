import BtcLean.Impl.ISA.X86.ExecuteHashType

/-!
  # The linked x86-64 signature encoding call

  Checked claims:
  * The checked call passes the receiver and the original signature
    slice with one byte removed from the length.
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

private def encodeCall := isa_region btcdAMD64ParseBaseSigAndPubkey 235 34

/-- The flag-clear branch calls checkSignatureEncoding with the actual
data pointer, adjusted length, original capacity and receiver. -/
theorem invokeEncoding
    (mapped : Mapped btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size)
    (write : UserSpan p.writable sp 200) (top : r 4 = sp + 56) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigAndPubkeyBase + 235, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckSignatureEncodingBase ∧ t.regs 4 = sp + 48 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 9 ∧
      t.regs 3 = r 7 ∧ t.regs 1 = r 2 ∧ t.regs 7 = r 8 ∧
      t.mem = storeLE 8 m (sp + 48) (btcdAMD64ParseBaseSigAndPubkeyBase + 269)) := by
  have code := region_mapped mapped 235 34
  rw [← encodeCall.property] at code
  have fetch : UserSpan p.executable (btcdAMD64ParseBaseSigAndPubkeyBase + 235)
      encodeCall.val.size := ex.field 235 34 (by decide +kernel)
  x86_block code
  rw [← BitVec.add_assoc]
  x86_block code
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
