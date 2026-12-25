import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.RV64.DigestBlocks

/-!
  # The code of chainhash.DoubleHashH on RV64

  OP_HASH256 calls a function that hashes twice with SHA-256. The function
  clears its result, calls Sum256 on the argument, copies the digest, calls
  Sum256 on the copy, and copies the second digest twice.

  Checked claims:
  * Each part before, between and after the two calls does what the source says.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f d : Word}

/-- The zero loop changes only its 32 bytes. -/
theorem cleared_changes : Changes [(d, 32)] m (ByteLoop.store4 m d fun _ => 0) := by
  intro x off
  have far : 32 ≤ (x - d).toNat := off _ (.head _)
  have part (o : Nat) (fits : o + 8 ≤ 32) (q : Memory) (v : Word) :
      storeLE 8 q (d + BitVec.ofNat 64 o) v x = q x := by
    refine ite_eq_right ?_
    rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (x - d).isLt
    omega
  have low := part 0 (by decide)
  rw [show d + BitVec.ofNat 64 0 = d from BitVec.add_zero _] at low
  exact (part 24 (by decide) _ _).trans ((part 16 (by decide) _ _).trans
    ((part 8 (by decide) _ _).trans (low _ _)))

/-- A change of the frame leaves the code alone. -/
theorem frame_code {code : Array (BitVec 8)} {base : Word} {heap : Memory} {o l n : Nat}
    (run : TextAccess p base code.size) (write : Span p.writable f n) (fits : o + l ≤ n)
    (h : Changes [(f + word o, l)] m heap) (image : Mapped base code m) :
    Mapped base code heap := by
  refine h.mapped (fun r one => ?_) image
  obtain rfl := List.mem_singleton.mp one
  exact codeAway (write.field o l fits) run.2

/-- Open the frame and find the result. -/
theorem twice_open (run : TextAccess p btcdRV64DoubleHashHBase btcdRV64DoubleHashH.size)
    (image : Mapped btcdRV64DoubleHashHBase btcdRV64DoubleHashH m) (stack : r 2 = f + word 128)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (f + word 128).toNat)
    (write : Span p.writable f 192) (align : f.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64DoubleHashHBase, r, m⟩ fun t =>
      t.pc = btcdRV64DoubleHashHBase + word 46 ∧ t.regs 5 = f + word 136 ∧
      t.regs 6 = f + word 136 + 32 ∧ t.regs 2 = f ∧
      (∀ i, i ≠ 2 → i ≠ 5 → i ≠ 6 → t.regs i = r i) ∧
      t.mem = storeLE 8 (storeLE 8 (storeLE 8 m f (r 1)) f (r 1)) (f + word 168) (r 10) := by
  change r 2 = f + 128#64 at stack
  change (readLE m (r 27 + 16) 8).toNat < (f + 128#64).toNat at room
  rw [show btcdRV64DoubleHashHBase = btcdRV64DoubleHashHBase + BitVec.ofNat 64 0 from rfl]
  digest_piece btcdRV64DoubleHashH btcdRV64DoubleHashHBase 0 46
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by simpa using room)]
  rv_block mapped
  frame_run mapped ex guard write align [stack]
  refine putCode mapped ex (Spend.rvSlot write align (by decide) (by decide) (by decide))
    fun next => ?_
  clear mapped
  rv_block next 46
  subst eq
  refine ⟨_, .refl, rfl, rfl, ?_, BitVec.add_zero _, fun i a b c => ?_, ?_⟩
  · simp [put, word]
  · simp [put, a, b, c]
  simp [word]

/-- Call Sum256 on the argument. -/
private theorem start_call (run : TextAccess p btcdRV64DoubleHashHBase btcdRV64DoubleHashH.size)
    (image : Mapped btcdRV64DoubleHashHBase btcdRV64DoubleHashH m) :
    CheckedArrives p ⟨btcdRV64DoubleHashHBase + word 84, r, m⟩ fun t =>
      t.pc = btcdRV64Sha256TrampolineBase ∧ t.regs 1 = btcdRV64DoubleHashHBase + word 88 ∧
      (∀ i, i ≠ 1 → t.regs i = r i) ∧ t.mem = m := by
  digest_piece btcdRV64DoubleHashH btcdRV64DoubleHashHBase 84 4
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, fun i a => by simp [put, a], rfl⟩

/-- Open the frame, clear the result and call Sum256. -/
theorem twice_start (run : TextAccess p btcdRV64DoubleHashHBase btcdRV64DoubleHashH.size)
    (image : Mapped btcdRV64DoubleHashHBase btcdRV64DoubleHashH m) (stack : r 2 = f + word 128)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (f + word 128).toNat)
    (write : Span p.writable f 192) (align : f.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64DoubleHashHBase, r, m⟩ fun t =>
      t.pc = btcdRV64Sha256TrampolineBase ∧ t.regs 1 = btcdRV64DoubleHashHBase + word 88 ∧
      t.regs 2 = f ∧ (∀ i, i ≠ 1 → i ≠ 2 → i ≠ 5 → i ≠ 6 → t.regs i = r i) ∧
      readLE t.mem f 8 = r 1 ∧ Changes [(f + word 0, 128), (f + word 136, 56)] m t.mem := by
  refine (twice_open run image stack guard room write align).next
    fun ⟨_, r1, m1⟩ ⟨pc, dst, stop, sp, same, mem⟩ => ?_
  dsimp only at pc dst stop sp same mem
  subst pc
  have first : Changes [(f + word 0, 128), (f + word 136, 56)] m m1 := by
    rw [mem]
    exact ((Changes.store (.head _) (off := 0) (by decide) (by simp [word]) _ _).trans
      (.store (.head _) (off := 0) (by decide) (by simp [word]) _ _)).trans
      (.store (.tail _ (.head _)) (off := 32) (by decide) (by simp [word, BitVec.add_assoc]) _ _)
  have link : readLE m1 f 8 = r 1 := by
    have far : DisjointRead (f + word 168) 8 (f + word 0) 8 :=
      frame_apart write.1 (by decide) (by decide) (by decide)
    rw [show f + word 0 = f from BitVec.add_zero _] at far
    rw [mem, far.read_store]
    exact Scan.read_eight ..
  have image1 : Mapped btcdRV64DoubleHashHBase btcdRV64DoubleHashH m1 := by
    refine first.mapped (fun r one => ?_) image
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl <;> exact
      codeAway (write.field _ _ (by dsimp only; omega)) run.2
  refine (ByteLoop.zero (part_access run 46 (by decide) (by decide))
    (part_mapped image1 46 (by decide) (by decide)) (by rw [stop, dst])
    (by rw [dst]; exact write.field 136 32 (by decide))).next
      fun ⟨_, r2, m2⟩ ⟨pc2, same2, mem2⟩ => ?_
  dsimp only at pc2 same2 mem2
  rw [dst] at mem2
  have wipe : Changes [(f + word 136, 32)] m1 m2 := mem2 ▸ cleared_changes
  have image2 := frame_code run write (by decide) wipe image1
  have link2 : readLE m2 f 8 = readLE m1 f 8 := by
    refine wipe.read fun r one => ?_
    obtain rfl := List.mem_singleton.mp one
    have far : DisjointRead (f + word 136) 32 (f + word 0) 8 :=
      frame_apart write.1 (by decide) (by decide) (by decide)
    rwa [show f + word 0 = f from BitVec.add_zero _] at far
  rw [show btcdRV64DoubleHashHBase + word 46 + 38 = btcdRV64DoubleHashHBase + word 84 from rfl]
    at pc2
  subst pc2
  refine (start_call run image2).next fun ⟨_, r3, m3⟩ ⟨pc3, link3, same3, mem3⟩ => ?_
  dsimp only at mem3 same3
  subst mem3
  refine ⟨_, .refl, pc3, link3, (same3 2 (by decide)).trans ((same2 2 (by decide)).trans sp),
    fun i a b c d => (same3 i a).trans ((same2 i c).trans (same i b c d)), link2.trans link,
    first.trans ?_⟩
  refine wipe.parts fun r one => ?_
  obtain rfl := List.mem_singleton.mp one
  exact ⟨_, .tail _ (.head _), fun x hit => lt_trans (show _ < 32 from hit) (by dsimp only; omega)⟩

/-- Prepare the copy of the first digest. -/
private theorem again_open (run : TextAccess p btcdRV64DoubleHashHBase btcdRV64DoubleHashH.size)
    (image : Mapped btcdRV64DoubleHashHBase btcdRV64DoubleHashH m) (stack : r 2 = f) :
    CheckedArrives p ⟨btcdRV64DoubleHashHBase + word 88, r, m⟩ fun t =>
      t.pc = btcdRV64DoubleHashHBase + word 98 ∧ t.regs 10 = f + word 64 ∧
      t.regs 7 = f + word 8 ∧ t.regs 6 = f + word 8 + 32 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
      t.mem = m := by
  digest_piece btcdRV64DoubleHashH btcdRV64DoubleHashHBase 88 10
  rv_block mapped 10
  subst eq
  refine ⟨_, .refl, ?_, ?_, ?_, ?_, stack, rfl, rfl⟩ <;>
    simp [put, stack, word, BitVec.add_assoc]

/-- Call Sum256 on the copy. -/
private theorem again_call (run : TextAccess p btcdRV64DoubleHashHBase btcdRV64DoubleHashH.size)
    (image : Mapped btcdRV64DoubleHashHBase btcdRV64DoubleHashH m) (stack : r 2 = f) :
    CheckedArrives p ⟨btcdRV64DoubleHashHBase + word 170, r, m⟩ fun t =>
      t.pc = btcdRV64Sha256TrampolineBase ∧ t.regs 1 = btcdRV64DoubleHashHBase + word 182 ∧
      t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = f + word 64 ∧ t.regs 11 = 32 ∧
      t.regs 12 = 32 ∧ t.mem = m := by
  digest_piece btcdRV64DoubleHashH btcdRV64DoubleHashHBase 170 12
  rv_block mapped
  subst eq
  refine ⟨_, .refl, rfl, rfl, stack, rfl, ?_, rfl, rfl, rfl⟩
  simp [put, stack, word]

/-- Copy the first digest and call Sum256 on the copy. -/
theorem twice_again (run : TextAccess p btcdRV64DoubleHashHBase btcdRV64DoubleHashH.size)
    (image : Mapped btcdRV64DoubleHashHBase btcdRV64DoubleHashH m) (stack : r 2 = f)
    (read : Span p.readable f 192) (write : Span p.writable f 192) :
    CheckedArrives p ⟨btcdRV64DoubleHashHBase + word 88, r, m⟩ fun t =>
      t.pc = btcdRV64Sha256TrampolineBase ∧ t.regs 1 = btcdRV64DoubleHashHBase + word 182 ∧
      t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = f + word 64 ∧ t.regs 11 = 32 ∧
      t.regs 12 = 32 ∧ Prefix m t.mem (f + word 8) (f + word 64) 32 32 := by
  refine (again_open run image stack).next fun ⟨_, r1, m1⟩ ⟨pc, dst, src, stop, sp, g, mem⟩ => ?_
  dsimp only at pc dst src stop sp g mem
  subst pc mem
  refine ((ByteLoop.roundLow (part_access run 98 (by decide) (by decide))).loop
    (part_access run 98 (by decide) (by decide)) (part_mapped image 98 (by decide) (by decide))
    (by rw [stop, src]) ?_ (by rw [src]; exact read.field 8 32 (by decide))
    (by rw [dst]; exact write.field 64 32 (by decide)) (by decide)).next
      fun ⟨_, r2, m2⟩ ⟨pc2, same, mem2⟩ => ?_
  · rw [dst, src]
    exact frame_apart (size := 192) write.1 (by decide) (by decide) (by decide)
  dsimp only at pc2 same mem2
  rw [dst, src] at mem2
  rw [show btcdRV64DoubleHashHBase + word 98 + 72 = btcdRV64DoubleHashHBase + word 170 from rfl]
    at pc2
  subst pc2
  have copied : Prefix m1 m2 (f + word 8) (f + word 64) 32 32 := mem2 ▸ ByteCopy.copied_words
  have image2 := frame_code (heap := m2) (o := 64) (l := 32) run write (by decide)
    (copy_changes copied ⟨_, .head _, 0, (BitVec.add_zero _).symm, le_rfl⟩) image
  refine (again_call run image2 ((same 2 (by decide) (by decide) (by decide)).trans sp)).next
    fun ⟨_, r3, m3⟩ ⟨pc3, link, sp3, g3, one, two, three, mem3⟩ => ?_
  dsimp only at mem3
  subst mem3
  exact ⟨_, .refl, pc3, link, sp3, g3.trans ((same 27 (by decide) (by decide) (by decide)).trans g),
    one, two, three, copied⟩

/-- Prepare the copy of the second digest. -/
private theorem last_open (run : TextAccess p btcdRV64DoubleHashHBase btcdRV64DoubleHashH.size)
    (image : Mapped btcdRV64DoubleHashHBase btcdRV64DoubleHashH m) (stack : r 2 = f) :
    CheckedArrives p ⟨btcdRV64DoubleHashHBase + word 182, r, m⟩ fun t =>
      t.pc = btcdRV64DoubleHashHBase + word 192 ∧ t.regs 7 = f + word 96 ∧
      t.regs 8 = f + word 8 ∧ t.regs 6 = f + word 8 + 32 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
      t.mem = m := by
  digest_piece btcdRV64DoubleHashH btcdRV64DoubleHashHBase 182 10
  rv_block mapped 10
  subst eq
  refine ⟨_, .refl, ?_, ?_, ?_, ?_, stack, rfl, rfl⟩ <;>
    simp [put, stack, word, BitVec.add_assoc]

/-- Prepare the copy to the result. -/
private theorem last_next (run : TextAccess p btcdRV64DoubleHashHBase btcdRV64DoubleHashH.size)
    (image : Mapped btcdRV64DoubleHashHBase btcdRV64DoubleHashH m) (stack : r 2 = f) :
    CheckedArrives p ⟨btcdRV64DoubleHashHBase + word 264, r, m⟩ fun t =>
      t.pc = btcdRV64DoubleHashHBase + word 274 ∧ t.regs 7 = f + word 136 ∧
      t.regs 8 = f + word 96 ∧ t.regs 6 = f + word 96 + 32 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
      t.mem = m := by
  digest_piece btcdRV64DoubleHashH btcdRV64DoubleHashHBase 264 10
  rv_block mapped 10
  subst eq
  refine ⟨_, .refl, ?_, ?_, ?_, ?_, stack, rfl, rfl⟩ <;>
    simp [put, stack, word, BitVec.add_assoc]

/-- Close the frame. -/
private theorem last_return (run : TextAccess p btcdRV64DoubleHashHBase btcdRV64DoubleHashH.size)
    (image : Mapped btcdRV64DoubleHashHBase btcdRV64DoubleHashH m) (stack : r 2 = f) {link : Word}
    (home : readLE m f 8 = link) (even : link &&& ~~~1 = link) (read : DataAccess p.readable f 8) :
    CheckedArrives p ⟨btcdRV64DoubleHashHBase + word 346, r, m⟩ fun t =>
      t.pc = link ∧ t.regs 2 = f + word 128 ∧ t.regs 27 = r 27 ∧ t.mem = m := by
  subst home
  digest_piece btcdRV64DoubleHashH btcdRV64DoubleHashHBase 346 8
  rv_block mapped
  rw [stack]
  exact ⟨read, even, rfl, trivial⟩

/-- Copy the second digest to the result and return. -/
theorem twice_last (run : TextAccess p btcdRV64DoubleHashHBase btcdRV64DoubleHashH.size)
    (image : Mapped btcdRV64DoubleHashHBase btcdRV64DoubleHashH m) (stack : r 2 = f)
    (read : Span p.readable f 192) (write : Span p.writable f 192) (align : f.toNat % 8 = 0)
    {link : Word} (home : readLE m f 8 = link) (even : link &&& ~~~1 = link) :
    CheckedArrives p ⟨btcdRV64DoubleHashHBase + word 182, r, m⟩ fun t =>
      t.pc = link ∧ t.regs 2 = f + word 128 ∧ t.regs 27 = r 27 ∧
      (∀ i < 32, t.mem (f + word 136 + word i) = m (f + word 8 + word i)) ∧
      Changes [(f + word 0, 128), (f + word 136, 56)] m t.mem := by
  refine (last_open run image stack).next fun ⟨_, r1, m1⟩ ⟨pc, dst, src, stop, sp, g, mem⟩ => ?_
  dsimp only at pc dst src stop sp g mem
  subst pc mem
  refine (ByteCopy.copyWords (part_mapped image 192 (by decide) (by decide))
    (part_access run 192 (by decide) (by decide)) (by rw [stop, src])
    (by rw [src]; exact read.field 8 32 (by decide))
    (by rw [dst]; exact write.field 96 32 (by decide)) ?_).next
      fun ⟨_, r2, m2⟩ ⟨pc2, same, copied⟩ => ?_
  · rw [dst, src]
    exact frame_apart (size := 192) write.1 (by decide) (by decide) (by decide)
  dsimp only at pc2 same copied
  rw [dst, src] at copied
  rw [show btcdRV64DoubleHashHBase + word 192 + 72 = btcdRV64DoubleHashHBase + word 264 from rfl]
    at pc2
  subst pc2
  have image2 := frame_code (heap := m2) (o := 96) (l := 32) run write (by decide)
    (copy_changes copied ⟨_, .head _, 0, (BitVec.add_zero _).symm, le_rfl⟩) image
  have sp2 := (same 2 (by decide) (by decide) (by decide)).trans sp
  have g2 := (same 27 (by decide) (by decide) (by decide)).trans g
  refine (last_next run image2 sp2).next
    fun ⟨_, r3, m3⟩ ⟨pc3, dst3, src3, stop3, sp3, g3, mem3⟩ => ?_
  dsimp only at pc3 dst3 src3 stop3 sp3 g3 mem3
  subst pc3 mem3
  refine (ByteCopy.copyWords (part_mapped image2 274 (by decide) (by decide))
    (part_access run 274 (by decide) (by decide)) (by rw [stop3, src3])
    (by rw [src3]; exact read.field 96 32 (by decide))
    (by rw [dst3]; exact write.field 136 32 (by decide)) ?_).next
      fun ⟨_, r4, m4⟩ ⟨pc4, same4, again⟩ => ?_
  · rw [dst3, src3]
    exact frame_apart (size := 192) write.1 (by decide) (by decide) (by decide)
  dsimp only at pc4 same4 again
  rw [dst3, src3] at again
  rw [show btcdRV64DoubleHashHBase + word 274 + 72 = btcdRV64DoubleHashHBase + word 346 from rfl]
    at pc4
  subst pc4
  have image4 := frame_code (heap := m4) (o := 136) (l := 32) run write (by decide)
    (copy_changes again ⟨_, .head _, 0, (BitVec.add_zero _).symm, le_rfl⟩) image2
  have kept (o : Nat) (low : 8 ≤ o) (high : o + 32 ≤ 192) :
      DisjointRead (f + word o) 32 f 8 := by
    have far : DisjointRead (f + word o) 32 (f + word 0) 8 :=
      frame_apart write.1 high (by decide) (.inr low)
    rwa [show f + word 0 = f from BitVec.add_zero _] at far
  have home4 : readLE m4 f 8 = link := (again.1 _ _ (kept 136 (by decide) (by decide))).trans
    ((copied.1 _ _ (kept 96 (by decide) (by decide))).trans home)
  have slot : DataAccess p.readable f 8 := by
    simpa using Spend.rvSlot (off := 0) (n := 8) read align (by decide) (by decide) (by decide)
  have sp4 := (same4 2 (by decide) (by decide) (by decide)).trans sp3
  refine (last_return run image4 sp4 home4 even slot).next
    fun ⟨_, r5, m5⟩ ⟨pc5, sp5, g5, mem5⟩ => ?_
  dsimp only at mem5
  subst mem5
  refine ⟨_, .refl, pc5, sp5, g5.trans ((same4 27 (by decide) (by decide) (by decide)).trans
    (g3.trans g2)), fun i hi => (again.2 i hi).trans (copied.2 i hi), ?_⟩
  exact (copy_changes copied ⟨_, .head _, 96, by simp [word], by dsimp only; omega⟩).trans
    (copy_changes again ⟨_, .tail _ (.head _), 0, (BitVec.add_zero _).symm, by
      dsimp only; omega⟩)

end BtcLean.Impl.ISA.RV64.Digest
