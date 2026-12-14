import BtcLean.Impl.ISA.X86.ExecuteEncodingNext

/-!
  # The linked x86-64 public-key result test

  Checked claims:
  * A failed key parse skips signature parsing.
  * A successful key parse calls ECDSASignatureParses on the
    signature data pointer, shortened length and original capacity.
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

private def inspectKey := isa_region btcdAMD64ParseBaseSigAndPubkey 331 27

/-- AL alone selects the failed parse path or the signature parsing call. -/
theorem branchKey (s : State)
    (mapped : Mapped btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey s.mem)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size)
    (read : UserSpan p.readable sp 200) (write : UserSpan p.writable sp 200)
    (pc : s.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 331)
    (top : s.regs 4 = sp + 56) (accepted : Bool)
    (bit : (s.regs 0).truncate 8 = if accepted then 1 else 0) :
    CheckedArrives p s (fun t =>
      t.regs 5 = s.regs 5 ∧ t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧
      t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
      if accepted then
        t.pc = btcdAMD64ECDSASignatureParsesBase ∧ t.regs 4 = sp + 48 ∧
        t.regs 0 = readLE s.mem (sp + 168) 8 ∧ t.regs 3 = readLE s.mem (sp + 96) 8 ∧
        t.regs 1 = readLE s.mem (sp + 184) 8 ∧
        t.mem = storeLE 8 s.mem (sp + 48) (btcdAMD64ParseBaseSigAndPubkeyBase + 358)
      else t.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 398 ∧ t.regs 4 = sp + 56 ∧
        t.mem = s.mem) := by
  have code := region_mapped mapped 331 27
  rw [← inspectKey.property] at code
  have fetch : UserSpan p.executable (btcdAMD64ParseBaseSigAndPubkeyBase + 331)
      inspectKey.val.size := ex.field 331 27 (by decide +kernel)
  cases s with
  | mk addr r f m fs =>
    dsimp only at *
    subst addr
    x86_block code
    rw [bit]
    cases accepted
    · rw [ite_eq_left (by decide)]
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, top, rfl⟩
    rw [ite_eq_right (by decide), ← BitVec.add_assoc]
    x86_block code
    simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
      BitVec.reduceAdd]
    exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), Spend.xSlot read (by decide),
      Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
