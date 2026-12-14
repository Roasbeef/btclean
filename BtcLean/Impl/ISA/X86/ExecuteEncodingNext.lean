import BtcLean.Impl.ISA.X86.ExecuteEncodingCheck

/-!
  # The two linked calls after the encoding checks

  Checked claims:
  * Both nil returns reload the key words from the same three slots.
  * The calls push distinct links to the next parser tests.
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

variable {s : State}

private def policyCall := isa_region btcdAMD64ParseBaseSigAndPubkey 269 37

/-- With a nil error the parser reloads the actual key slice and enters
checkPubKeyEncoding with the link to its next branch. -/
theorem invokeKeyEncoding
    (mapped : Mapped btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey s.mem)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size)
    (read : UserSpan p.readable sp 200) (write : UserSpan p.writable sp 200)
    (pc : s.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 269)
    (top : s.regs 4 = sp + 56) (ok : s.regs 0 = 0) :
    CheckedArrives p s (fun t => t.pc = btcdAMD64CheckPubKeyEncodingBase ∧ t.regs 4 = sp + 48 ∧
      t.regs 5 = s.regs 5 ∧ t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧
      t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
      t.regs 0 = readLE s.mem (sp + 192) 8 ∧
      t.regs 3 = readLE s.mem (sp + 144) 8 ∧ t.regs 1 = readLE s.mem (sp + 152) 8 ∧
      t.regs 7 = readLE s.mem (sp + 160) 8 ∧
      t.mem = storeLE 8 s.mem (sp + 48) (btcdAMD64ParseBaseSigAndPubkeyBase + 306)) := by
  have code := region_mapped mapped 269 37
  rw [← policyCall.property] at code
  have fetch : UserSpan p.executable (btcdAMD64ParseBaseSigAndPubkeyBase + 269)
      policyCall.val.size := ex.field 269 37 (by decide +kernel)
  cases s with
  | mk addr r f m fs =>
    dsimp only at *
    subst addr
    x86_block code
    rw [ok, ite_eq_right (by decide), ← BitVec.add_assoc]
    x86_block code
    simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
      BitVec.reduceAdd]
    exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
      Spend.xSlot read (by decide), Spend.xSlot read (by decide), Spend.xSlot write (by decide),
      by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def keyCall := isa_region btcdAMD64ParseBaseSigAndPubkey 306 25

/-- With a nil error the parser reloads the actual key slice and enters
ECDSAPubKeyParses with the link to its next branch. -/
theorem invokeKeyParsing
    (mapped : Mapped btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey s.mem)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size)
    (read : UserSpan p.readable sp 200) (write : UserSpan p.writable sp 200)
    (pc : s.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 306)
    (top : s.regs 4 = sp + 56) (ok : s.regs 0 = 0) :
    CheckedArrives p s (fun t => t.pc = btcdAMD64ECDSAPubKeyParsesBase ∧ t.regs 4 = sp + 48 ∧
      t.regs 5 = s.regs 5 ∧ t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧
      t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
      t.regs 0 = readLE s.mem (sp + 144) 8 ∧ t.regs 3 = readLE s.mem (sp + 152) 8 ∧
      t.regs 1 = readLE s.mem (sp + 160) 8 ∧
      t.mem = storeLE 8 s.mem (sp + 48) (btcdAMD64ParseBaseSigAndPubkeyBase + 331)) := by
  have code := region_mapped mapped 306 25
  rw [← keyCall.property] at code
  have fetch : UserSpan p.executable (btcdAMD64ParseBaseSigAndPubkeyBase + 306)
      keyCall.val.size := ex.field 306 25 (by decide +kernel)
  cases s with
  | mk addr r f m fs =>
    dsimp only at *
    subst addr
    x86_block code
    rw [ok, ite_eq_right (by decide), ← BitVec.add_assoc]
    x86_block code
    simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
      BitVec.reduceAdd]
    exact ⟨Spend.xSlot read (by decide),
      Spend.xSlot read (by decide), Spend.xSlot read (by decide), Spend.xSlot write (by decide),
      by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
