import BtcLean.Impl.ISA.X86.DigestCode
import BtcLean.Impl.ISA.X86.DigestMoves
import BtcLean.Impl.ISA.X86.NipBlocks
import BtcLean.Impl.ISA.X86.StackTactic

/-!
  # Tactics for the code of the hash opcodes on x86-64

  The five functions differ in the size of their frame, in the size of the
  digest and in the number of copies. The tactics here run the parts between the
  calls. Their first arguments are the offsets of the frame in the order return
  address, frame pointer, engine, array, item, capacity and length.
-/

namespace BtcLean.Impl.ISA.X86.Digest

set_option hygiene false in
/-- Start a block. -/
macro (name := digestBlock) "x86_digest_block" : tactic => `(tactic| (
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_))

set_option hygiene false in
/-- Ask for the top item. -/
macro (name := digestOpens) "x86_digest_opens " open_:tactic:max vm_:num : tactic => `(tactic| (
  intro sp g link vm depth first s h deep run engine access
  x86_digest_block
  $open_
  simp only [engine]
  go_put user code h text $vm_ 8 vm rfl
  go_step text run [engine]
  exact ⟨access, h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩))

set_option hygiene false in
/-- Return the error of an empty stack. -/
macro (name := digestBad) "x86_digest_bad " ret_:num bp:num : tactic => `(tactic| (
  intro sp g link depth cost first s l h home canonical run bad
  have ret : BtcLean.Impl.Btcd.RiscV.readLE s.mem (sp + BitVec.ofNat 64 $ret_) 8 = link :=
    h.holds ($ret_, 8, link) home
  x86_digest_block
  go_step text run []
  rw [ite_eq_left (by simpa using bad)]
  go_step text run [ret]
  exact ⟨h.get user $bp 8 (by decide), h.get user $ret_ 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, bad⟩))

set_option hygiene false in
/-- Save the item and ask for an array. -/
macro "x86_digest_save " ptr_:num room_:num len_:num type_:term:max : tactic => `(tactic| (
  intro sp g link vm depth cost first s x h deep run item
  x86_digest_block
  go_step text run [item.fine.1]
  rw [ite_eq_right (by decide)]
  go_step text run [item.room]
  go_put user code h text $room_ 8 (word x.cap) rfl
  go_step text run [item.size]
  go_put user code h text $len_ 8 (word x.bytes.length) rfl
  go_step text run [item.ptr]
  go_put user code h text $ptr_ 8 x.ptr rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show _ + _ = $type_ by decide⟩))

set_option hygiene false in
/-- Ask for the hash of the item. -/
macro "x86_digest_ask " obj_:num ptr_:num room_:num len_:num : tactic => `(tactic| (
  intro sp g link vm obj depth cost first s x h deep run made
  simp only [saved, Nat.reduceSub, Nat.reduceAdd] at h
  x86_digest_block
  go_step text run [made]
  go_put user code h text $obj_ 8 obj rfl
  go_step text run [known% h $ptr_ 8 x.ptr, known% h $len_ 8 (word x.bytes.length),
    known% h $room_ 8 (word x.cap)]
  refine ⟨h.get user $ptr_ 8 (by decide), h.get user $len_ 8 (by decide),
    h.get user $room_ 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl, _, ?_,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩
  exact h.forget (by
    intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    rcases mem with rfl | rfl | rfl <;> simp)))

set_option hygiene false in
/-- Start the copies of the digest. -/
macro (name := digestCopy) "x86_digest_copy" : tactic => `(tactic| (
  intro sp g link vm obj depth cost first s digest h run found own free
  simp only [Nat.reduceSub, Nat.reduceAdd] at h own ⊢
  x86_digest_block))

set_option hygiene false in
/-- Run the two vector moves of one copy. The second move starts `gap` bytes
after the first one. -/
macro (name := digestMove) "x86_digest_move " gap:num copy:term:max : tactic => `(tactic| (
  have c := $copy
  refine c.begins code (gap := $gap) rfl (by decide) (by first | rfl | bv_decide)
    (by first | rfl | bv_decide) (by first | rfl | bv_decide) (by first | rfl | bv_decide)
    fun _ half text => ?_
  go_step text run []
  refine c.ends code (gap := $gap) rfl (by decide) half (by first | rfl | bv_decide)
    (by first | rfl | bv_decide) (by first | rfl | bv_decide) (by first | rfl | bv_decide)
    fun _ h grown same text => ?_
  replace own := own.after grown
  replace found := fun i lt => (same i lt).trans (found i lt)
  clear c half))

set_option hygiene false in
/-- Push the array and return nil. The last two arguments are the start of the
code and the distance of the write barrier. -/
macro "x86_digest_push " ret_:num bp:num vm_:num here:ident far:num : tactic => `(tactic| (
  intro rs sp g link vm main depth cost slots first s x xs b long room quiet canonical run at_ free
  simp only [Nat.reduceSub, Nat.reduceAdd] at b ⊢
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have limit : BtcLean.Impl.Btcd.RiscV.readLE s.mem (vm + 304) 8 = word slots := by
    have := b.holds.limit
    rwa [BitVec.add_assoc] at this
  have count : BtcLean.Impl.Btcd.RiscV.readLE s.mem (vm + 296) 8 = word xs.length := by
    have := b.holds.count
    rwa [BitVec.add_assoc] at this
  have ⟨load16, load8, load0⟩ := b.loads user
  rw [BitVec.add_assoc] at load16 load8
  go_step text run [known% h $vm_ 8 vm, limit, count, b.holds.table, next_count]
  refine ⟨h.get user $vm_ 8 (by decide), load16, load8, load0, ?_⟩
  go_append user code quiet text run b free $here $far x at_
    (show _ = word x.bytes.length by rw [long]; rfl) (show _ = word x.cap by rw [room]; rfl)
  have k := b.stage.kept
  have ret := known% k $ret_ 8 link
  go_step text run [BitVec.add_assoc]
  exact ⟨k.get user $bp 8 (by decide), k.get user $ret_ 8 (by decide),
    by rwa [show BtcLean.Impl.Btcd.RiscV.readLE _ (sp + BitVec.ofNat 64 $ret_) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, b.forget nofun⟩))

end BtcLean.Impl.ISA.X86.Digest
