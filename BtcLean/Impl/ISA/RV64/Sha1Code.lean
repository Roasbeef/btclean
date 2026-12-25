import BtcLean.Impl.ISA.RV64.DigestBlocks

/-!
  # The code of btcd's OP_SHA1 on RV64

  The function copies the 20 bytes of the digest twice inside the frame and then
  to the array, without a loop.

  Checked claims:
  * The function has the shape of a hash opcode.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions}

/-- The numbers of the function. -/
def sha1Layout : DigestLayout := ⟨152, 20, 66, 88, 100, 594, 728⟩

/-- The code of OP_SHA1. -/
theorem sha1_code (run : TextAccess p btcdRV64OpSha1Base btcdRV64OpSha1.size) :
    DigestCode p btcdRV64OpSha1Base btcdRV64OpSha1 sha1Layout btcdRV64DigestTypeBase
      btcdRV64Sha1SumTrampolineBase := by
  refine ⟨?start, ?fail, ?make, ?hash, ?copy, ?push, ?done, by decide, by decide⟩
  case start => digest_start btcdRV64OpSha1 btcdRV64OpSha1Base 66 152
  case fail => digest_fail btcdRV64OpSha1 btcdRV64OpSha1Base 66 690
  case make => digest_make btcdRV64OpSha1 btcdRV64OpSha1Base 66 22
  case hash => digest_hash btcdRV64OpSha1 btcdRV64OpSha1Base 88 12
  case copy =>
    intro r m f obj image stack home read write align into gap
    replace home : readLE m (f + 144) 8 = obj := home
    have code1 := part_access (n := ByteCopy.fromHigh.size) run 108 (by decide) (by decide)
    have code2 := part_access (n := ByteCopy.fromLow.size) run 272 (by decide) (by decide)
    have code3 := part_access (n := ByteCopy.fromHigh.size) run 434 (by decide) (by decide)
    digest_piece btcdRV64OpSha1 btcdRV64OpSha1Base 100 12
    rv_block mapped 8
    subst eq
    simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
    refine CheckedArrives.next (ByteCopy.copyHigh (r := put (put r 6 (f + 100)) 7 (f + 8))
      (part_mapped image 108 (by decide) (by decide +kernel)) code1
      (codeAway (write.field 100 20 (by decide)) code1.2) (read.field 8 20 (by decide))
      (write.field 100 20 (by decide))
      (frame_apart write.1 (by decide) (by decide) (.inr (by decide)))) fun ⟨_, r1, m1⟩
        ⟨pc1, same1, copy1⟩ => ?_
    dsimp only at pc1 same1 copy1
    subst pc1
    have home1 : readLE m1 (f + 144) 8 = obj :=
      (copy_slot (off := 100) (slot := 144) copy1 (by decide) (by decide) write.1).trans home
    have image1 := Scan.Framed.mapped copy1.1 (codeAway (write.field 100 20 (by decide)) run.2)
      image
    have stack1 : r1 2 = f := (same1 2 (by decide)).trans stack
    have thread1 : r1 27 = r 27 := same1 27 (by decide)
    have from1 : r1 6 = f + 100 := same1 6 (by decide)
    change CheckedArrives p ⟨btcdRV64OpSha1Base + BitVec.ofNat 64 268, r1, m1⟩ _
    refine region_enter (isa_region btcdRV64OpSha1 268 8).property image1 run (by decide) rfl
      fun site eq mapped ex => ?_
    rv_block mapped 4
    subst eq
    simp only [stack1, BitVec.add_assoc, BitVec.reduceAdd]
    have clear : DisjointRead (f + word 80) 20 (f + word 100) 20 :=
      frame_apart write.1 (by decide) (by decide) (.inl (by decide))
    have source : put r1 7 (f + 80) 6 = f + 100 := from1
    refine CheckedArrives.next (ByteCopy.copyLow (r := put r1 7 (f + 80))
      (part_mapped image1 272 (by decide) (by decide +kernel)) code2
      (codeAway (write.field 80 20 (by decide)) code2.2)
      (by rw [source]; exact read.field 100 20 (by decide)) (write.field 80 20 (by decide))
      (by rw [source]; exact clear)) fun ⟨_, r2, m2⟩ ⟨pc2, same2, copy2⟩ => ?_
    dsimp only at pc2 same2
    rw [source] at copy2
    subst pc2
    have home2 : readLE m2 (f + 144) 8 = obj :=
      (copy_slot (off := 80) (slot := 144) copy2 (by decide) (by decide) write.1).trans home1
    have image2 := Scan.Framed.mapped copy2.1 (codeAway (write.field 80 20 (by decide)) run.2)
      image1
    have stack2 : r2 2 = f := (same2 2 (by decide)).trans stack1
    have thread2 : r2 27 = r 27 := (same2 27 (by decide)).trans thread1
    have from2 : r2 7 = f + 80 := same2 7 (by decide)
    change CheckedArrives p ⟨btcdRV64OpSha1Base + BitVec.ofNat 64 432, r2, m2⟩ _
    refine region_enter (isa_region btcdRV64OpSha1 432 6).property image2 run (by decide) rfl
      fun site eq mapped ex => ?_
    rv_block mapped 2
    subst eq
    simp only [stack2, home2, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
    have source' : put r2 6 obj 7 = f + 80 := from2
    refine CheckedArrives.next (ByteCopy.copyHigh (r := put r2 6 obj)
      (part_mapped image2 434 (by decide) (by decide +kernel)) code3 (codeAway into code3.2)
      (by rw [source']; exact read.field 80 20 (by decide)) into
      (by rw [source']; exact gap.field 80 20 (by decide))) fun ⟨_, r3, m3⟩
        ⟨pc3, same3, copy3⟩ => ?_
    dsimp only at pc3 same3
    rw [source'] at copy3
    subst pc3
    obtain ⟨changes, bytes⟩ := copy_thrice (size := 112) copy1 copy2 copy3 (by decide) (by decide)
      (by decide) (by decide)
    refine ⟨_, .refl, rfl, (same3 2 (by decide)).trans stack2,
      (same3 27 (by decide)).trans thread2, fun _ => same3 6 (by decide), changes,
      fun i hi => ?_⟩
    rw [← BitVec.add_assoc]
    exact bytes i hi
  case push =>
    digest_push btcdRV64OpSha1 btcdRV64OpSha1Base 594 148 192 144
    rw [ite_eq_left (by rw [beq_iff_eq]; subst eq; exact (quiet 20).trans off)]
    rv_block mapped 134
    subst eq
    exact ⟨slot_first 8 write align (by decide) (by decide), _, .refl, rfl, stack, rfl,
      by rw [← reg rfl]; exact row_done⟩
  case done => digest_done btcdRV64OpSha1 btcdRV64OpSha1Base 728 14

end BtcLean.Impl.ISA.RV64.Digest
