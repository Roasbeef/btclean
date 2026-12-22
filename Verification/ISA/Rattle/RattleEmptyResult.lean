import RattleEmptyRoundTrip

/-!
  # The return from the empty signature handler

  Checked claims:
  * A nil error and spare stack capacity lead to the result stores after twelve cycles.
  * The six final cycles restore the caller and return to the dispatcher.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.Btcd.RiscV (DisjointRead)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.Execute

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add _

/-- A nil return reloads the engine and checks the available stack slot.
The array, incremented length and engine reach the branch's own stores. -/
theorem empty_room
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (aligned : sp.toNat % 8 = 0) (engine : vm.toNat % 8 = 0)
    (top : r 4 = sp) (nil : r 0 = 0)
    (link : UserSpan p.readable (sp + 1096) 8)
    (saved : readLE m (sp + 1096) 8 = vm)
    (read : UserSpan p.readable vm 440)
    (head : SliceAt m (vm + 288) main 0 1003) :
    Segment p ⟨btcdAMD64OpcodeCheckSigBase + 2775, r, f, m, fs⟩ (fun k t => k = 12 ∧
      t.pc = btcdAMD64OpcodeCheckSigBase + 2903 ∧ t.regs 4 = sp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 2 = vm ∧ t.regs 0 = main ∧ t.regs 3 = 1 ∧ t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using head.1
  have depth : readLE m (vm + 296) 8 = 0 := by simpa [BitVec.add_assoc] using head.2.1
  have cap : readLE m (vm + 304) 8 = 1003 := by simpa [BitVec.add_assoc] using head.2.2
  rattle_block mapped
  rw [nil, ite_eq_right (by decide)]
  rattle_block mapped
  simp only [zeroAdd, top, saved, data, depth, cap]
  refine ⟨link, frame_slot aligned (by decide), Spend.xSlot read (by decide),
    frame_slot engine (by decide), Spend.xSlot read (by decide), frame_slot engine (by decide),
    Spend.xSlot read (by decide), frame_slot engine (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  exact Segment.stop (by dsimp only; decide)
    ⟨rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The empty-signature epilogue returns nil through the saved dispatcher link. -/
theorem empty_handler_return {bp : Word}
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (read : UserSpan p.readable sp 1064) (top : r 4 = sp) (aligned : sp.toNat % 8 = 0)
    (saved : readLE m (sp + 1048#64) 8 = bp)
    (link : readLE m (sp + 1056#64) 8 = btcdAMD64DispatchOpcodeBase + 2543) :
    ReturnSegment p ⟨btcdAMD64OpcodeCheckSigBase + 2963, r, f, m, fs⟩ (fun k t => k = 6 ∧
      t.pc = btcdAMD64DispatchOpcodeBase + 2543 ∧ t.regs 4 = sp + 1064 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = 0) := by
  rattle_return mapped
  simp only [top, BitVec.reduceAdd]
  have target : (readLE m (sp + 1056#64) 8).toNat < 2 ^ 47 := by rw [link]; decide
  exact ⟨Spend.xSlot read (by decide), frame_slot aligned (by decide),
    Spend.xSlot read (by decide), frame_slot aligned (by decide), target, link, rfl, saved⟩

#assert_axioms empty_room
#assert_axioms empty_handler_return

end BtcLean.Impl.ISA.X86.Rattle
