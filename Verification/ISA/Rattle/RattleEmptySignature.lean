import RattleCheckSigSave

/-!
  # The empty signature branch of btcd CHECKSIG

  Checked claims:
  * The two legacy fields, flag word and zero length select the direct public key check.
  * The three saved key words are reloaded before the call stores its real return link.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs : Word}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add _

/-- With no witness context, an empty signature reaches the direct
false-result branch with the original receiver and frame. -/
theorem select_empty_signature {bits : Word}
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (top : r 4 = sp + 296) (engine : r 9 = vm)
    (aligned : vm.toNat % 8 = 0) (access : UserSpan p.readable vm 440)
    (program : readLE m (vm + 392) 8 = 0) (flags : readLE m (vm + 0) 4 = bits)
    (clear : ((bits.truncate 32).zeroExtend 64).getLsbD 20 = false)
    (taproot : readLE m (vm + 424) 8 = 0) (empty : r 3 = 0) :
    Segment p ⟨btcdAMD64OpcodeCheckSigBase + 154, r, f, m, fs⟩ (fun k t => k = 10 ∧
      t.pc = btcdAMD64OpcodeCheckSigBase + 2743 ∧
      t.regs 4 = sp + 296 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 9 = vm ∧ t.mem = m) := by
  rattle_block mapped
  simp only [zeroAdd, engine, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), frame_slot aligned (by decide), ?_⟩
  rw [program, ite_eq_right (by decide)]
  rattle_block mapped
  simp only [zeroAdd, engine, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_, ?_⟩
  · change (vm + 0#64).toNat % 4 = 0
    rw [BitVec.add_zero]
    omega
  rw [flags, ite_eq_left (by simpa using clear)]
  rattle_block mapped
  simp only [zeroAdd, engine, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), frame_slot aligned (by decide), ?_⟩
  rw [taproot, ite_eq_right (by decide)]
  rattle_block mapped
  rw [ite_eq_left (by simpa using empty)]
  exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, engine, rfl⟩

/-- The direct call reloads the public key from its three spill
slots and pushes the return link to the nil test. -/
theorem call_empty_encoding
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (aligned : sp.toNat % 8 = 0) (top : r 4 = sp + 296) (read : UserSpan p.readable sp 1400)
    (write : UserSpan p.writable sp 1400) :
    Segment p ⟨btcdAMD64OpcodeCheckSigBase + 2743, r, f, m, fs⟩ (fun k t => k = 5 ∧
      t.pc = btcdAMD64CheckPubKeyEncodingBase ∧ t.regs 4 = sp + 288 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 9 ∧ t.regs 3 = readLE m (sp + 712) 8 ∧
      t.regs 1 = readLE m (sp + 656) 8 ∧ t.regs 7 = readLE m (sp + 688) 8 ∧
      t.mem = storeLE 8 m (sp + 288) (btcdAMD64OpcodeCheckSigBase + 2775)) := by
  rattle_block mapped
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), frame_slot aligned (by decide),
    Spend.xSlot read (by decide), frame_slot aligned (by decide),
    Spend.xSlot read (by decide), frame_slot aligned (by decide),
    Spend.xSlot write (by decide), frame_slot aligned (by decide), ?_⟩
  exact Segment.stop (by dsimp only; decide)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#assert_axioms select_empty_signature
#assert_axioms call_empty_encoding

end BtcLean.Impl.ISA.X86.Rattle
