import BtcLean.Impl.ISA.X86.ExecuteValueSpills

/-!
  # The x86-64 CHECKSIG hash-type byte

  Checked claims:
  * The parser reads the actual selected signature's last byte.
  * Clearing bit 11 selects the legacy path to checkSignatureEncoding.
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

private def hashLoad := isa_region btcdAMD64ParseBaseSigAndPubkey 82 23

/-- With strict encoding off the byte parser saves the observed hash type
and follows its jump to the flag-clear path. -/
theorem readHashTypeWith {bits : Word}
    (mapped : Mapped btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size)
    (write : UserSpan p.writable sp 200) (top : r 4 = sp + 56)
    (access : UserSpan p.readable (r 9) 4) (flags : readLE m (r 9) 4 = bits)
    (clear : ((bits.truncate 32).zeroExtend 64).getLsbD 11 = false)
    (sig : UserSpan p.readable (r 7 + (r 6 + (-1))) 1) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigAndPubkeyBase + 82, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 235 ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 9 = r 9 ∧
      t.regs 7 = r 7 ∧ t.regs 6 = readLE m (r 7 + (r 6 + (-1))) 1 ∧
      t.regs 2 = r 2 ∧ t.regs 8 = r 8 ∧
      t.mem = storeLE 4 m (sp + 92) (readLE m (r 7 + (r 6 + (-1))) 1)) := by
  have code := region_mapped mapped 82 23
  rw [← hashLoad.property] at code
  have fetch : UserSpan p.executable (btcdAMD64ParseBaseSigAndPubkeyBase + 82) hashLoad.val.size :=
    ex.field 82 23 (by decide +kernel)
  x86_block code
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  have addr : r 6 + (r 7 + (-1)) = r 7 + (r 6 + (-1)) := by
    rw [← BitVec.add_assoc, BitVec.add_comm (r 6), BitVec.add_assoc]
  rw [show r 9 + 0 = r 9 from BitVec.add_zero _, flags, addr]
  refine ⟨access, sig, Spend.xSlot write (by decide), ?_⟩
  have stored := code.afterStore 4 (readLE m (r 7 + (r 6 + (-1))) 1)
    ((missesText write fetch).storeField 92 4 (by decide))
  rw [show btcdAMD64ParseBaseSigAndPubkeyBase + 94#64 =
    btcdAMD64ParseBaseSigAndPubkeyBase + 82#64 + 12#64 from rfl]
  x86_block stored
  rw [ite_eq_left (by simpa using clear)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The all-clear flag word also saves the hash type before the encoding check. -/
theorem readHashType
    (mapped : Mapped btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size)
    (write : UserSpan p.writable sp 200) (top : r 4 = sp + 56)
    (access : UserSpan p.readable (r 9) 4) (flags : readLE m (r 9) 4 = 0)
    (sig : UserSpan p.readable (r 7 + (r 6 + (-1))) 1) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigAndPubkeyBase + 82, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 235 ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 9 = r 9 ∧
      t.regs 7 = r 7 ∧ t.regs 6 = readLE m (r 7 + (r 6 + (-1))) 1 ∧
      t.regs 2 = r 2 ∧ t.regs 8 = r 8 ∧
      t.mem = storeLE 4 m (sp + 92) (readLE m (r 7 + (r 6 + (-1))) 1)) :=
  readHashTypeWith mapped ex write top access flags rfl sig

end BtcLean.Impl.ISA.X86.Execute
