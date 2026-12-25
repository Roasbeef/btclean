import BtcLean.Impl.ISA.RV64.ByteCopy
import BtcLean.Impl.ISA.RV64.DigestBlocks
import BtcLean.Impl.ISA.RV64.HashTwiceCode
import BtcLean.Impl.ISA.RV64.WitnessStartCode

/-!
  # The hash of a witness script in verifyWitnessProgram on RV64

  The function copies the digest of the last witness item twice within its frame.
  Then it compares the second copy with the program.

  Checked claims:
  * The bytes that it compares are the digest and the program.
  * After a mismatch it makes an error, and else it goes on.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Digest
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f vm prog : Word}

/-- Prepare the first copy of the digest. -/
private theorem first_copy (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f) :
    CheckedArrives p ⟨verify + word 418, r, m⟩ fun t =>
      t.pc = verify + word 428 ∧ t.regs 7 = f + word 304 ∧ t.regs 8 = f + word 8 ∧
        t.regs 6 = f + word 8 + 32 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.mem = m := by
  digest_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 418 10
  rv_block mapped 10
  subst eq
  refine ⟨_, .refl, ?_, ?_, ?_, ?_, stack, rfl, rfl⟩ <;>
    simp [put, stack, word, BitVec.add_assoc]

/-- Prepare the second copy. -/
private theorem next_copy (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f) :
    CheckedArrives p ⟨verify + word 500, r, m⟩ fun t =>
      t.pc = verify + word 512 ∧ t.regs 10 = f + word 114 ∧ t.regs 7 = f + word 304 ∧
        t.regs 6 = f + word 304 + 32 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.mem = m := by
  digest_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 500 12
  rv_block mapped 12
  subst eq
  refine ⟨_, .refl, ?_, ?_, ?_, ?_, stack, rfl, rfl⟩ <;>
    simp [put, stack, word, BitVec.add_assoc]

/-- The call of the comparison. -/
private theorem equal_call (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (read : Span p.readable f 432) (align : f.toNat % 8 = 0) (saved : readLE m (f + 392) 8 = vm)
    (known : Known p m vm prog 32) :
    CheckedArrives p ⟨verify + word 584, r, m⟩ fun t =>
      t.pc = btcdRV64MemEqualTrampolineBase ∧ t.regs 1 = verify + word 612 ∧ t.regs 2 = f ∧
        t.regs 27 = r 27 ∧ t.regs 10 = f + word 114 ∧ t.regs 11 = prog ∧ t.regs 12 = 32 ∧
        t.mem = m := by
  obtain ⟨engine, lined, first, some_, long, version⟩ := known
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot engine lined fits (by decide) even
  digest_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 584 28
  rv_block mapped
  simp only [stack, saved, long]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  simp only [first]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, congrArg (· + _) stack, rfl, rfl, rfl⟩

/-- After the hash the function asks whether the digest is the program. -/
theorem compares (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (read : Span p.readable f 432) (write : Span p.writable f 432) (align : f.toNat % 8 = 0)
    (saved : readLE m (f + 392) 8 = vm) (known : Known p m vm prog 32)
    (away : DisjointRead f 432 vm 440) :
    CheckedArrives p ⟨verify + word 418, r, m⟩ fun t =>
      t.pc = btcdRV64MemEqualTrampolineBase ∧ t.regs 1 = verify + word 612 ∧ t.regs 2 = f ∧
        t.regs 27 = r 27 ∧ t.regs 10 = f + word 114 ∧ t.regs 11 = prog ∧ t.regs 12 = 32 ∧
        Changes [(f + word 8, 328)] m t.mem ∧
        ∀ i < 32, t.mem (f + word 114 + word i) = m (f + word 8 + word i) := by
  refine (first_copy run image stack).next fun ⟨_, r1, m1⟩ ⟨pc1, dst, src, stop, sp1, g1,
    mem1⟩ => ?_
  dsimp only at pc1 dst src stop sp1 g1 mem1
  subst pc1 mem1
  refine (ByteCopy.copyWords (part_mapped image 428 (by decide) (by decide +kernel))
    (part_access run 428 (by decide) (by decide)) (by rw [stop, src])
    (by rw [src]; exact read.field 8 32 (by decide))
    (by rw [dst]; exact write.field 304 32 (by decide)) (by
      rw [src, dst]
      exact frame_apart (size := 432) write.1 (by decide) (by decide) (.inr (by decide)))).next
    fun ⟨_, r2, m2⟩ ⟨pc2, same2, copy2⟩ => ?_
  dsimp only at pc2 same2 copy2
  rw [src, dst] at copy2
  rw [show verify + word 428 + 72 = verify + word 500 from rfl] at pc2
  subst pc2
  have image2 := frame_code (o := 304) (l := 32) run write (by decide)
    (copy_changes copy2 ⟨_, .head _, 0, (BitVec.add_zero _).symm, le_rfl⟩) image
  refine (next_copy run image2 ((same2 2 (by decide) (by decide) (by decide)).trans sp1)).next
    fun ⟨_, r3, m3⟩ ⟨pc3, dst3, src3, stop3, sp3, g3, mem3⟩ => ?_
  dsimp only at pc3 dst3 src3 stop3 sp3 g3 mem3
  subst pc3 mem3
  refine ((ByteLoop.roundLow (part_access run 512 (by decide) (by decide))).loop
    (part_access run 512 (by decide) (by decide)) (part_mapped image2 512 (by decide)
      (by decide +kernel)) (by rw [stop3, src3]) (by
      rw [src3, dst3]
      exact frame_apart (size := 432) write.1 (by decide) (by decide) (.inl (by decide)))
    (by rw [src3]; exact read.field 304 32 (by decide))
    (by rw [dst3]; exact write.field 114 32 (by decide)) (by decide)).next
    fun ⟨_, r4, m4⟩ ⟨pc4, same4, mem4⟩ => ?_
  dsimp only at pc4 same4 mem4
  rw [dst3, src3] at mem4
  rw [show verify + word 512 + 72 = verify + word 584 from rfl] at pc4
  subst pc4
  have copy4 := ByteCopy.copied_words (m := m3) (src := f + word 304) (dst := f + word 114)
  rw [← mem4] at copy4
  have image4 := frame_code (o := 114) (l := 32) run write (by decide)
    (copy_changes copy4 ⟨_, .head _, 0, (BitVec.add_zero _).symm, le_rfl⟩) image2
  have at_ (o l : Nat) (low : 8 ≤ o) (high : o + l ≤ 336) :
      ∃ r ∈ [(f + word 8, 328)], ∃ off, f + word o = r.1 + BitVec.ofNat 64 off ∧ off + l ≤ r.2 := by
    refine ⟨_, .head _, o - 8, ?_, by dsimp only; omega⟩
    dsimp only
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    congr 2
    omega
  have whole : Changes [(f + word 8, 328)] m1 m4 :=
    (copy_changes copy2 (at_ 304 32 (by decide) (by decide))).trans
      (copy_changes copy4 (at_ 114 32 (by decide) (by decide)))
  have engine (off : Nat) (fits : off + 8 ≤ 440) :
      readLE m4 (vm + word off) 8 = readLE m1 (vm + word off) 8 :=
    whole.read (.single ((away.storeField 8 328 (by decide)).field off 8 fits))
  have home : readLE m4 (f + word 392) 8 = readLE m1 (f + word 392) 8 :=
    whole.read (.single (frame_apart (size := 432) write.1 (by decide) (by decide)
      (.inl (by decide))))
  refine (equal_call run image4 ((same4 2 (by decide) (by decide) (by decide)).trans sp3) read align
    (home.trans saved) ⟨known.1, known.2.1, (engine 392 (by decide)).trans known.2.2.1,
      known.2.2.2.1, (engine 400 (by decide)).trans known.2.2.2.2.1,
      (engine 384 (by decide)).trans known.2.2.2.2.2⟩).next
    fun t ⟨pc, link, sp, g, a10, a11, a12, mem⟩ => ⟨_, .refl, pc, link, sp, ?_, a10, a11, a12, ?_,
      fun i lt => ?_⟩
  · exact g.trans ((same4 27 (by decide) (by decide) (by decide)).trans (g3.trans
      ((same2 27 (by decide) (by decide) (by decide)).trans g1)))
  · rw [mem]
    exact whole
  · rw [mem, copy4.2 i lt, copy2.2 i lt]

/-- The answer of the comparison decides between an error and the next step. -/
theorem matched (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) {same : Prop}
    (bit : r 10 = 0 ∨ r 10 = 1) (iff : r 10 = 1 ↔ same) :
    CheckedArrives p ⟨verify + word 612, r, m⟩ fun t =>
      ((same ∧ t.pc = verify + word 672) ∨ (¬same ∧ t.pc = verify + word 620)) ∧
        t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m := by
  digest_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 612 8
  rv_block mapped
  subst eq
  rcases bit with zero | one
  · rw [zero, ite_eq_right (by decide)]
    exact ⟨_, .refl, .inr ⟨fun yes => absurd (zero.symm.trans (iff.mpr yes)) (by decide), rfl⟩,
      rfl, rfl, rfl⟩
  · rw [one, ite_eq_left (by decide)]
    exact ⟨_, .refl, .inl ⟨iff.mp one, rfl⟩, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.WitnessStart
