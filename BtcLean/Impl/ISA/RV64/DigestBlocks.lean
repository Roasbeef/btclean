import BtcLean.Impl.ISA.RV64.ByteCopy
import BtcLean.Impl.ISA.RV64.DigestCode
import BtcLean.Impl.ISA.RV64.ExecutePushStore
import BtcLean.Impl.ISA.RV64.FrameRun
import BtcLean.Impl.ISA.RV64.LoopFrame

/-!
  # Tactics for the code of the hash opcodes on RV64

  The five functions share their shape. The tactics here run each part at the
  offsets of one function.

  Checked claims:
  * A part of a mapped function is mapped, and it stays executable.
  * A copy keeps the bytes that were copied before.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {m heap out : Memory} {base a b c : Word} {n : Nat}
  {code sub : Array (BitVec 8)}

/-- A part of the code is mapped. -/
theorem part_mapped (image : Mapped base code m) (off : Nat) (fits : off + sub.size ≤ code.size)
    (same : ∀ i, i < sub.size → code[off + i]! = sub[i]!) : Mapped (base + word off) sub m := by
  intro i hi
  rw [word, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (image (off + i) (by omega)).trans (same i hi)

/-- A part of the code is executable. -/
theorem part_access (run : TextAccess p base code.size) (off : Nat) (even : off % 2 = 0)
    (fits : off + n ≤ code.size) : TextAccess p (base + word off) n := by
  refine ⟨?_, run.2.field off _ fits⟩
  have := run.1
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- Other memory does not change with the depth and the new row. -/
theorem row_quiet {vm main one two three : Word} {d : Nat}
    (engine : DisjointRead (vm + 296) 8 a n)
    (slot : DisjointRead (StackPush.slot main d) 24 a n) :
    readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 296) one) (StackPush.slot main d + 8) two)
      (StackPush.slot main d + 16) three) a n = readLE m a n :=
  ((slot.storeField 16 8 (by decide)).read_store _ _).trans
    (((slot.storeField 8 8 (by decide)).read_store _ _).trans (engine.read_store _ _))

/-- The store of the address completes the row. -/
theorem row_done {vm main ptr len : Word} {d : Nat} :
    storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 296) (word (d + 1)))
      (StackPush.slot main d + 8) len) (StackPush.slot main d + 16) len) (StackPush.slot main d)
      ptr = StackPush.write m vm main d ptr len len := by
  rw [StackPush.write, show StackPush.slot main d + 0 = _ from BitVec.add_zero _]

/-- A copy to a listed range changes only listed bytes. -/
theorem copy_changes {rs : List (Word × Nat)} (h : Prefix m heap a b n n) (at_ : ∃ r ∈ rs,
    ∃ off, b = r.1 + BitVec.ofNat 64 off ∧ off + n ≤ r.2) : Changes rs m heap := by
  obtain ⟨⟨t, k⟩, mem, off, rfl, fits⟩ := at_
  exact Changes.framed (fun x l far => h.1 x l (far.storeField off n fits)) mem

/-- Two copies inside the frame and one to the array put the digest there. -/
theorem copy_thrice {f obj : Word} {one two size : Nat} {last : Memory}
    (h1 : Prefix m heap (f + word 8) (f + word one) n n)
    (h2 : Prefix heap out (f + word one) (f + word two) n n)
    (h3 : Prefix out last (f + word two) obj n n) (low1 : 8 ≤ one) (low2 : 8 ≤ two)
    (high1 : one + n ≤ size + 8) (high2 : two + n ≤ size + 8) :
    Changes [(f + word 8, size), (obj, n)] m last ∧
      ∀ i < n, last (obj + word i) = m (f + word 8 + word i) := by
  have place (o : Nat) (low : 8 ≤ o) : f + word o = f + word 8 + BitVec.ofNat 64 (o - 8) := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    congr 2
    omega
  refine ⟨((copy_changes h1 ⟨_, .head _, one - 8, place _ low1, ?_⟩).trans
    (copy_changes h2 ⟨_, .head _, two - 8, place _ low2, ?_⟩)).trans
      (copy_changes h3 ⟨_, .tail _ (.head _), 0, (BitVec.add_zero _).symm, ?_⟩), fun i hi =>
        (h3.2 i hi).trans ((h2.2 i hi).trans (h1.2 i hi))⟩ <;> dsimp only <;> omega

/-- Two parts of one range do not overlap. -/
theorem frame_apart {f : Word} {one two size k l : Nat} (bound : f.toNat + size ≤ 2 ^ 64)
    (fits : one + k ≤ size) (fits' : two + l ≤ size) (apart : one + k ≤ two ∨ two + l ≤ one) :
    DisjointRead (f + word one) k (f + word two) l := by
  intro i hi
  rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The slot of the array keeps its value during a copy inside the frame. -/
theorem copy_slot {f src : Word} {off slot size : Nat} (h : Prefix m heap src (f + word off) n n)
    (before : off + n ≤ slot) (small : slot + 8 ≤ size) (bound : f.toNat + size ≤ 2 ^ 64) :
    readLE heap (f + word slot) 8 = readLE m (f + word slot) 8 :=
  h.1 _ _ (frame_apart (one := off) bound (by omega) small (.inl before))

set_option hygiene false in
/-- Start a block at an offset. The arguments are the code, its address, the
offset and the length of the decoded region. -/
macro "digest_piece " code:ident base:ident off:num len:num : tactic => `(tactic| (
  change CheckedArrives p ⟨$base + BitVec.ofNat 64 $off, r, m⟩ _
  refine region_enter (isa_region $code $off $len).property image run (by decide) rfl
    fun site eq mapped ex => ?_))

set_option hygiene false in
/-- Open the frame and call for the removal of the top item. The arguments are
the length of the code and the size of the frame. -/
macro "digest_start " code:ident base:ident len:num size:num : tactic => `(tactic| (
  intro r m f vm image stack engine nil guard room small write align
  replace stack : r 2 = f + BitVec.ofNat 64 $size := stack
  replace small : f.toNat + $size < 2 ^ 64 := small
  have high : (f + BitVec.ofNat 64 $size).toNat = f.toNat + $size := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  change (readLE m (r 27 + 16) 8).toNat + $size ≤ (f + BitVec.ofNat 64 $size).toNat at room
  rw [show $base = $base + BitVec.ofNat 64 0 from rfl]
  digest_piece $code $base 0 $len
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [stack]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  try rw [show BitVec.ofNat 64 $size + -48 = BitVec.ofNat 64 128 from rfl]
  try rw [show BitVec.ofNat 64 $size + -24 = BitVec.ofNat 64 128 from rfl]
  rw [ite_eq_left (by rw [decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
  rv_block mapped
  frame_run mapped ex guard write align [stack]
  subst engine
  refine ⟨nil, _, .refl, ?_, ?_, BitVec.add_zero _, rfl, rfl, rfl, rfl⟩
    <;> (subst eq; rfl)))

set_option hygiene false in
/-- Return the error of an empty stack. The numbers are the offset of the test,
the length of the region and the size of the frame. -/
macro "digest_fail " code:ident base:ident off:num len:num : tactic => `(tactic| (
  intro r m f link image stack bad home even read
  subst home
  digest_piece $code $base $off $len
  rv_block mapped
  rw [ite_eq_left (by simpa using bad)]
  rv_block mapped
  rw [stack]
  refine ⟨read, even, rfl, ?_⟩
  simpa using bad))

set_option hygiene false in
/-- Keep the item and call for an array. -/
macro "digest_make " code:ident base:ident off:num len:num : tactic => `(tactic| (
  intro r m f image stack fine write align
  digest_piece $code $base $off $len
  rv_block mapped
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped
  frame_run mapped ex fine write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl⟩))

set_option hygiene false in
/-- Keep the array and call the hash function. -/
macro "digest_hash " code:ident base:ident off:num len:num : tactic => `(tactic| (
  intro r m f ptr len cap image stack one two three read write align
  digest_piece $code $base $off $len
  rv_block mapped
  frame_run mapped ex read write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, one, two, three, rfl⟩))

set_option hygiene false in
/-- Return nil. -/
macro "digest_done " code:ident base:ident off:num len:num : tactic => `(tactic| (
  intro r m f link image stack home even read
  subst home
  digest_piece $code $base $off $len
  rv_block mapped
  rw [stack]
  exact ⟨read, even, rfl, trivial⟩))

set_option hygiene false in
/-- Write the new depth and the lengths of the new row, and read the flag of the
write barrier. The numbers are the start and the length of the region and the
offsets of the engine and of the array in the frame. -/
macro "digest_push " code:ident base:ident off:num len:num vm:num obj:num : tactic => `(tactic| (
  intro r m f vm main obj d rows image stack home kept reg frame falign engine lined header few wide
    update write align flag off engineFlag slotFlag engineFrame slotFrame
  have a296 : DataAccess p.readable (vm + 296) 8 :=
    Spend.rvSlot engine lined (by decide) (by decide) (by decide)
  have a288 : DataAccess p.readable (vm + 288) 8 :=
    Spend.rvSlot engine lined (by decide) (by decide) (by decide)
  have a304 : DataAccess p.readable (vm + 304) 8 :=
    Spend.rvSlot engine lined (by decide) (by decide) (by decide)
  have first : readLE m (vm + 288) 8 = main := by
    simpa using header.1
  have long : readLE m (vm + 296) 8 = word d := by
    rw [show vm + 296 = vm + 288 + 8 by rw [BitVec.add_assoc]; rfl]; exact header.2.1
  have room : readLE m (vm + 304) 8 = word rows := by
    rw [show vm + 304 = vm + 288 + 16 by rw [BitVec.add_assoc]; rfl]; exact header.2.2
  have succ : word d + 1 = word (d + 1) := by simp [word, BitVec.ofNat_add]
  have home : readLE m (f + $vm) 8 = vm := home
  have kept : readLE m (f + $obj) 8 = obj := kept
  have place : 24 * word (d + 1) + (-24 + main) = StackPush.slot main d := by
    rw [← Execute.slotAddress main d, BitVec.add_assoc]
    rfl
  have shift (c : Word) : 24 * word (d + 1) + (-24 + (main + c)) = StackPush.slot main d + c := by
    rw [← place]
    simp only [BitVec.add_assoc]
  digest_piece $code $base $off $len
  rv_block mapped
  frame_run mapped ex frame frame falign [stack, home, a296, a288, a304, first, long, room, succ]
  have count (n : Nat) (h : n ≤ rows) : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_left (by rw [count _ few, count _ le_rfl]; simpa using few)]
  rv_block mapped
  frame_run mapped ex frame frame falign [stack, home, kept]
  refine putCode mapped ex update fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  simp only [place, shift, store64]
  row_store write align
  row_store write align
  have quiet (v : Word) := row_quiet (m := m) (one := word (d + 1)) (two := v) (three := v)
    engineFlag slotFlag
  refine ⟨by subst eq; exact flag, ?_⟩))

set_option hygiene false in
/-- The code for a digest of 20 bytes that is copied once. The arguments are the
code and its address. -/
macro "digest_twenty " code:ident base:ident : tactic => `(tactic| (
  refine ⟨?start, ?fail, ?make, ?hash, ?copy, ?push, ?done, by decide, by decide⟩
  case start => digest_start $code $base 60 112
  case fail => digest_fail $code $base 60 358
  case make => digest_make $code $base 60 22
  case hash => digest_hash $code $base 82 12
  case copy =>
    intro r m f obj image stack home read write align into gap
    digest_piece $code $base 94 10
    rv_block mapped 6
    replace home : readLE m (f + 104) 8 = obj := home
    frame_run mapped ex read write align [stack, home]
    subst eq
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have ex' := part_access (n := ByteCopy.fromHigh.size) run 100 (by decide) (by decide)
    obtain ⟨t, path, pc, same, copied⟩ := ByteCopy.copyHigh
      (r := put (put r 6 obj) 7 (f + 8)) (part_mapped (sub := ByteCopy.fromHigh) image 100
        (by decide) (by decide +kernel)) ex' (codeAway into ex'.2)
      (read.field 8 20 (by decide)) into (gap.field 8 20 (by decide))
    refine ⟨t, path, pc, (same 2 (by decide)).trans stack, same 27 (by decide),
      fun _ => same 6 (by decide),
      copy_changes copied ⟨_, .tail _ (.head _), 0, (BitVec.add_zero _).symm, le_rfl⟩, ?_⟩
    simp only [← BitVec.add_assoc]
    exact copied.2
  case push =>
    digest_push $code $base 260 146 152 104
    rw [ite_eq_left (by rw [beq_iff_eq]; subst eq; exact (quiet 20).trans off)]
    rv_block mapped 134
    subst eq
    exact ⟨slot_first 8 write align (by decide) (by decide), _, .refl, rfl, stack, rfl,
      by rw [← reg rfl]; exact row_done⟩
  case done => digest_done $code $base 394 12))

set_option hygiene false in
/-- The code for a digest of 32 bytes. -/
macro "digest_wide " code:ident base:ident : tactic => `(tactic| (
  refine ⟨?start, ?fail, ?make, ?hash, ?copy, ?push, ?done, by decide, by decide⟩
  case start => digest_start $code $base 64 176
  case fail => digest_fail $code $base 64 444
  case make => digest_make $code $base 64 22
  case hash => digest_hash $code $base 86 12
  case copy =>
    intro r m f obj image stack home read write align into gap
    replace home : readLE m (f + 168) 8 = obj := home
    have code1 := part_access (n := ByteLoop.fromLocal.size) run 108 (by decide) (by decide)
    have code2 := part_access (n := ByteLoop.fromLocal.size) run 190 (by decide) (by decide)
    have code3 := part_access (n := ByteLoop.fromLocal.size) run 270 (by decide) (by decide)
    digest_piece $code $base 98 14
    rv_block mapped 10
    subst eq
    simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
    refine CheckedArrives.next (ByteCopy.copyWords
      (r := put (put (put r 7 (f + 112)) 8 (f + 8)) 6 (f + 40)) (part_mapped image 108 (by decide)
        (by decide +kernel)) code1 (show f + 40 = f + 8 + 32 by rw [BitVec.add_assoc]; rfl)
      (read.field 8 32 (by decide)) (write.field 112 32 (by decide))
      (frame_apart write.1 (by decide) (by decide) (.inr (by decide)))) fun ⟨_, r1, m1⟩
        ⟨pc1, same1, copy1⟩ => ?_
    dsimp only at pc1 same1 copy1
    subst pc1
    have home1 : readLE m1 (f + 168) 8 = obj :=
      (copy_slot (off := 112) (slot := 168) copy1 (by decide) (by decide) write.1).trans home
    have image1 := Scan.Framed.mapped copy1.1 (codeAway (write.field 112 32 (by decide)) run.2)
      image
    have stack1 : r1 2 = f := (same1 2 (by decide) (by decide) (by decide)).trans stack
    have thread1 : r1 27 = r 27 := same1 27 (by decide) (by decide) (by decide)
    change CheckedArrives p ⟨$base + BitVec.ofNat 64 180, r1, m1⟩ _
    refine region_enter (isa_region $code 180 14).property image1 run (by decide) rfl
      fun site eq mapped ex => ?_
    rv_block mapped 10
    subst eq
    simp only [stack1, BitVec.add_assoc, BitVec.reduceAdd]
    refine CheckedArrives.next (ByteCopy.copyWords
      (r := put (put (put r1 7 (f + 80)) 8 (f + 112)) 6 (f + 144)) (part_mapped image1 190
        (by decide) (by decide +kernel)) code2
      (show f + 144 = f + 112 + 32 by rw [BitVec.add_assoc]; rfl)
      (read.field 112 32 (by decide)) (write.field 80 32 (by decide))
      (frame_apart write.1 (by decide) (by decide) (.inl (by decide)))) fun ⟨_, r2, m2⟩
        ⟨pc2, same2, copy2⟩ => ?_
    dsimp only at pc2 same2 copy2
    subst pc2
    have home2 : readLE m2 (f + 168) 8 = obj :=
      (copy_slot (off := 80) (slot := 168) copy2 (by decide) (by decide) write.1).trans home1
    have image2 := Scan.Framed.mapped copy2.1 (codeAway (write.field 80 32 (by decide)) run.2)
      image1
    have stack2 : r2 2 = f := (same2 2 (by decide) (by decide) (by decide)).trans stack1
    have thread2 : r2 27 = r 27 := (same2 27 (by decide) (by decide) (by decide)).trans thread1
    change CheckedArrives p ⟨$base + BitVec.ofNat 64 262, r2, m2⟩ _
    refine region_enter (isa_region $code 262 12).property image2 run (by decide) rfl
      fun site eq mapped ex => ?_
    rv_block mapped 8
    subst eq
    simp only [stack2, home2, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
    refine CheckedArrives.next (ByteCopy.copyWords
      (r := put (put (put r2 7 obj) 8 (f + 80)) 6 (f + 112)) (part_mapped image2 270
        (by decide) (by decide +kernel)) code3
      (show f + 112 = f + 80 + 32 by rw [BitVec.add_assoc]; rfl)
      (read.field 80 32 (by decide)) into (gap.field 80 32 (by decide))) fun ⟨_, r3, m3⟩
        ⟨pc3, same3, copy3⟩ => ?_
    dsimp only at pc3 same3 copy3
    subst pc3
    obtain ⟨changes, bytes⟩ := copy_thrice (size := 136) copy1 copy2 copy3 (by decide) (by decide)
      (by decide) (by decide)
    refine ⟨_, .refl, rfl, (same3 2 (by decide) (by decide) (by decide)).trans stack2,
      (same3 27 (by decide) (by decide) (by decide)).trans thread2, (nomatch ·), changes,
      fun i hi => ?_⟩
    rw [← BitVec.add_assoc]
    exact bytes i hi
  case push =>
    digest_push $code $base 342 154 216 168
    rw [ite_eq_right (by rw [bne_iff_ne]; subst eq; exact fun bad => bad ((quiet 32).trans off))]
    rv_block mapped
    have load : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 296) (word (d + 1)))
        (StackPush.slot main d + 8) 32) (StackPush.slot main d + 16) 32) (r 2 + 168) 8 = obj := by
      rw [stack]
      exact (row_quiet (engineFrame.field 168 8 (by decide))
        (slotFrame.field 168 8 (by decide))).trans kept
    rw [load, stack]
    refine ⟨Spend.rvSlot frame falign (by decide) (by decide) (by decide), ?_⟩
    rv_block mapped 142
    subst eq
    exact ⟨slot_first 8 write align (by decide) (by decide), _, .refl, rfl, stack, rfl,
      row_done⟩
  case done => digest_done $code $base 484 12))

end BtcLean.Impl.ISA.RV64.Digest
