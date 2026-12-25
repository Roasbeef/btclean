import BtcLean.Impl.ISA.RV64.ByteCopy
import BtcLean.Impl.ISA.RV64.DigestBlocks
import BtcLean.Impl.ISA.RV64.HashTwiceCode
import BtcLean.Impl.ISA.RV64.WitnessStartCode

/-!
  # The blocks that store the leaf hash in verifyWitnessProgram on RV64

  Before a tapscript runs, the function asks tapLeafHash for the hash of the
  script. It copies the reply within its frame and then to the Taproot data of
  the engine.

  Checked claims:
  * `leafAsk`: the call has the leaf version 0xc0 and the script.
  * `leafKeep`: the first copy goes to the frame.
  * `leafStore`: the second copy goes to the 32 bytes at offset 28 of the Taproot
    data.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Digest
open BtcLean.Impl.ISA.RV64.WitnessStart (verify)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f vm o text len cap : Word}

/-- The call of tapLeafHash. -/
theorem leafAsk (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (read : Span p.readable f 432) (align : f.toNat % 8 = 0) (one : readLE m (f + 224) 8 = text)
    (two : readLE m (f + 152) 8 = len) (three : readLE m (f + 168) 8 = cap) :
    CheckedArrives p ⟨verify + word 2540, r, m⟩ fun t =>
      t.pc = btcdRV64TapLeafHashBase ∧ t.regs 1 = verify + word 2554 ∧ t.regs 2 = f ∧
        t.regs 27 = r 27 ∧ t.regs 10 = -64 ∧ t.regs 11 = text ∧ t.regs 12 = len ∧
        t.regs 13 = cap ∧ t.mem = m := by
  digest_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 2540 14
  rv_block mapped
  simp only [stack, one, two, three]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A copy loop in the code of the function. -/
private theorem loop_text {off : Nat} (image : Mapped verify btcdRV64VerifyWitnessProgram m)
    (same : ByteLoop.fromLocal = region btcdRV64VerifyWitnessProgram off 72) :
    Mapped (verify + word off) ByteLoop.fromLocal m :=
  same ▸ region_mapped image off 72

/-- Prepare the first copy. -/
private theorem first_copy (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f) :
    CheckedArrives p ⟨verify + word 2554, r, m⟩ fun t =>
      t.pc = verify + word 2564 ∧ t.regs 7 = f + word 304 ∧ t.regs 8 = f + word 8 ∧
        t.regs 6 = f + word 8 + 32 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.mem = m := by
  digest_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 2554 10
  rv_block mapped 10
  subst eq
  refine ⟨_, .refl, ?_, ?_, ?_, ?_, stack, rfl, rfl⟩ <;>
    simp [put, stack, word, BitVec.add_assoc]

/-- The function copies the reply within its frame. -/
theorem leafKeep (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (read : Span p.readable f 432) (write : Span p.writable f 432) :
    CheckedArrives p ⟨verify + word 2554, r, m⟩ fun t =>
      t.pc = verify + word 2636 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
        Changes [(f + word 304, 32)] m t.mem ∧
        ∀ i < 32, t.mem (f + word 304 + word i) = m (f + word 8 + word i) := by
  refine (first_copy run image stack).next fun ⟨_, r1, m1⟩ ⟨pc1, dst, src, stop, sp1, g1,
    mem1⟩ => ?_
  dsimp only at pc1 dst src stop sp1 g1 mem1
  subst pc1 mem1
  refine (ByteCopy.copyWords
    (loop_text image (isa_region btcdRV64VerifyWitnessProgram 2564 72).property)
    (part_access run 2564 (by decide) (by decide)) (by rw [stop, src])
    (by rw [src]; exact read.field 8 32 (by decide))
    (by rw [dst]; exact write.field 304 32 (by decide)) (by
      rw [src, dst]
      exact frame_apart (size := 432) write.1 (by decide) (by decide) (.inr (by decide)))).next
    fun ⟨_, r2, m2⟩ ⟨pc2, same2, copy2⟩ => ?_
  dsimp only at pc2 same2 copy2
  rw [src, dst] at copy2
  exact ⟨_, .refl, pc2, (same2 2 (by decide) (by decide) (by decide)).trans sp1,
    (same2 27 (by decide) (by decide) (by decide)).trans g1,
    copy_changes copy2 ⟨_, .head _, 0, (BitVec.add_zero _).symm, le_rfl⟩, copy2.2⟩

/-- Prepare the second copy. -/
private theorem next_copy (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (read : Span p.readable f 432) (align : f.toNat % 8 = 0) (saved : readLE m (f + 392) 8 = vm)
    (engine : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (held : readLE m (vm + 424) 8 = o) (object : Span p.readable o 1) :
    CheckedArrives p ⟨verify + word 2636, r, m⟩ fun t =>
      t.pc = verify + word 2656 ∧ t.regs 7 = o + word 28 ∧ t.regs 8 = f + word 304 ∧
        t.regs 6 = f + word 304 + 32 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.mem = m := by
  digest_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 2636 20
  rv_block mapped 20
  simp only [stack, saved, held]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot engine lined (by decide) (by decide) (by decide), ?_⟩
  subst eq
  refine ⟨⟨Nat.mod_one _, object⟩, _, .refl, ?_, ?_, ?_, ?_, stack, rfl, rfl⟩ <;>
    simp [put, word, BitVec.add_assoc]

/-- The function copies the hash to the Taproot data. -/
theorem leafStore (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (read : Span p.readable f 432) (align : f.toNat % 8 = 0) (saved : readLE m (f + 392) 8 = vm)
    (engine : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (held : readLE m (vm + 424) 8 = o) (object : Span p.readable o 1)
    (write : Span p.writable (o + word 28) 32) (apart : DisjointRead (o + word 28) 32 f 432) :
    CheckedArrives p ⟨verify + word 2636, r, m⟩ fun t =>
      t.pc = verify + word 2728 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
        Changes [(o + word 28, 32)] m t.mem ∧
        ∀ i < 32, t.mem (o + word 28 + word i) = m (f + word 304 + word i) := by
  refine (next_copy run image stack read align saved engine lined held object).next
    fun ⟨_, r1, m1⟩ ⟨pc1, dst, src, stop, sp1, g1, mem1⟩ => ?_
  dsimp only at pc1 dst src stop sp1 g1 mem1
  subst pc1 mem1
  refine (ByteCopy.copyWords
    (loop_text image (isa_region btcdRV64VerifyWitnessProgram 2656 72).property)
    (part_access run 2656 (by decide) (by decide)) (by rw [stop, src])
    (by rw [src]; exact read.field 304 32 (by decide)) (by rw [dst]; exact write) (by
      rw [src, dst]
      exact apart.field 304 32 (by decide))).next
    fun ⟨_, r2, m2⟩ ⟨pc2, same2, copy2⟩ => ?_
  dsimp only at pc2 same2 copy2
  rw [src, dst] at copy2
  exact ⟨_, .refl, pc2, (same2 2 (by decide) (by decide) (by decide)).trans sp1,
    (same2 27 (by decide) (by decide) (by decide)).trans g1,
    copy_changes copy2 ⟨_, .head _, 0, (BitVec.add_zero _).symm, le_rfl⟩, copy2.2⟩

end BtcLean.Impl.ISA.RV64.WitnessTree
