import BtcLean.Impl.ISA.RV64.SigHashesFrame

/-!
  # The blocks of btcd's hash of all outpoints on RV64

  calcHashPrevOuts keeps its buffer in its frame. For each input it appends the
  32 bytes of the transaction identifier and the four bytes of the output
  index, and at the end it passes the bytes to Sum256. Each block between two
  calls is symbolic.

  Checked claims:
  * Each block sets the argument registers of the call that follows it.
  * The loop passes the inputs in the order of the transaction.
  * The last blocks return the hash in the result area.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev prevs : Word := btcdRV64HashPrevOutsBase

/-- The parts of the stack that the function may change: its frame, and the
result and the spill slot of the caller. -/
abbrev prevsArea : List (Nat × Nat) := [(0, 176), (184, 40)]

/-- The words that the loop keeps: the number of inputs and the link. -/
abbrev prevsFields (link n : Word) : Fields := [(112, 8, n), (0, 8, link)]

/-- The state of the function in its frame. -/
abbrev InPrevs := ReadyIn 224 prevsArea

/-- The state of the function with its buffer. -/
abbrev OnPrevs := FrameStage 224 prevsArea 128

variable {p : Permissions} {H : GoHeap} {S sp g link tx n table row at_ : Word}
  {D depth cost size k : Nat} {I : Word → Prop} {start : Memory} {s : State} {msg : List UInt8}

/-- The prologue saves the link. -/
theorem prevsEnter (code : Linked p I start (prevs, btcdRV64HashPrevOuts))
    (h : GoLocals writerAssert p H ⟨S, D, 48⟩ g I start start [(8, 40)] [] 0 s.mem)
    (deep : 176 ≤ D) (pc : s.pc = prevs) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) :
    CheckedArrives p s fun u =>
      InPrevs p H (S - word 176) g (D - 176) I start start (prevs + 40) [(0, 8, link)] 0 u ∧
        u.regs 5 = S - word 176 + word 184 ∧ u.regs 6 = S - word 176 + word 184 + 32 ∧
        u.regs 10 = s.regs 10 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 176, D - 176, 224⟩ g I start start prevsArea []
      0 s.mem := h.deeper (k := 176) deep rfl
  have base : S + -176 = S - word 176 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  have below : (S + -48).toNat = S.toNat - 48 := by
    rw [show S + -48 = S - word 48 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  rw [ite_eq_left (by rw [decide_eq_true_iff, below]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_until text ex 40
  exact ⟨_, .refl, ⟨rfl, rfl, thread, seat⟩, rfl, rfl, rfl⟩

/-- The function clears its buffer and reads the table of the inputs. -/
theorem prevsLoad (code : Linked p I start (prevs, btcdRV64HashPrevOuts))
    (h : InPrevs p H sp g depth I start start (prevs + 40 + 38) [(0, 8, link)] cost s)
    (arg : s.regs 10 = tx) (whole : Tx p I start tx) :
    CheckedArrives p s fun u =>
      OnPrevs p H sp g depth I start (prevs + 224)
        (prevsFields link (readLE start (tx + 16) 8)) cost 0 [] u ∧
        u.regs 5 = sp + word 128 ∧ u.regs 6 = readLE start (tx + 8) 8 ∧ u.regs 8 = word 0 ∧
        u.regs 7 = readLE start (tx + 16) 8 := by
  refine from_pc (h.pc.trans (by decide : prevs + 40 + 38 = prevs + 78)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack]
  refine put h.locals code 128 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  refine put seat code 136 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  refine put seat code 144 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  refine put seat code 152 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  refine put seat code 160 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  have seat : FrameSeat writerAssert p H ⟨sp, depth, 224⟩ g I start prevsArea 128
      [(0, 8, link)] cost [] m5 := ⟨seat.forget (by simp), 0, 0, emptyBuffer
      fun i mem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl
        · exact seat.holds (128, 8, 0) (by simp)
        · exact seat.holds (136, 8, 0) (by simp)
        · exact seat.holds (144, 8, 0) (by simp)
        exact seat.holds (152, 8, 0) (by simp)⟩
  obtain ⟨g0, t0⟩ := whole.field seat.locals.frame 8 (by decide) (by decide)
  obtain ⟨g1, t1⟩ := whole.field seat.locals.frame 16 (by decide) (by decide)
  rv_window text ex
  simp only [h.stack, arg]
  erw [t0, t1]
  refine ⟨g0, g1, hold seat code 112 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_⟩
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat, Nat.le_refl _⟩,
    rfl, rfl, rfl, rfl⟩

/-- The function writes the transaction identifier of the next input. -/
theorem prevsTest (code : Linked p I start (prevs, btcdRV64HashPrevOuts))
    (h : OnPrevs p H sp g depth I start (prevs + 224) (prevsFields link n) cost size msg s)
    (r5 : s.regs 5 = sp + word 128) (r6 : s.regs 6 = at_) (r8 : s.regs 8 = word k)
    (r7 : s.regs 7 = n) (few : n.toNat < 2 ^ 63) (lt : k < n.toNat)
    (cell : DataAccess p.readable at_ 8 ∧ ∀ m, GoFrame p H ⟨sp, depth, 224⟩ g I start m →
      readLE m at_ 8 = row) (entry : DataAccess p.readable row 1) :
    CheckedArrives p s fun u =>
      OnPrevs p H sp g depth I start btcdRV64BufferWriteTrampolineBase
        ((120, 8, row) :: (168, 8, at_) :: (104, 8, word k) :: prevsFields link n) cost size msg
        u ∧ u.regs 1 = prevs + 144 ∧ u.regs 10 = sp + word 128 ∧ u.regs 11 = row ∧
        u.regs 12 = 32 ∧ u.regs 13 = 32 := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_left (by rw [r8, r7, decide_eq_true_iff, counter few lt.le]; exact lt)]
  rv_window text ex
  simp only [h.stack, r8]
  refine hold h.seat code 104 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, r6]
  refine hold seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack, r6, cell.2 _ seat.locals.frame]
  refine ⟨cell.1, hold seat code 120 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
  rv_window text ex
  exact ⟨entry, _, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩,
    by change _ + _ = _; decide, r5, rfl, rfl, rfl⟩

/-- The function clears the four bytes for the output index. -/
theorem prevsClear (code : Linked p I start (prevs, btcdRV64HashPrevOuts))
    (h : OnPrevs p H sp g depth I start (prevs + 144)
      ((120, 8, row) :: (168, 8, at_) :: (104, 8, word k) :: prevsFields link n) cost size msg s) :
    CheckedArrives p s fun u =>
      OnPrevs p H sp g depth I start (prevs + 160)
        ((120, 8, row) :: (168, 8, at_) :: (104, 8, word k) :: prevsFields link n) cost size msg
        u := by
  refine from_pc h.pc ?_
  have frame := h.seat.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have room (off : Nat) (slot : Slot 224 (word off) 1 := by decide) :
      DataAccess p.writable (sp + word off) 1 := frame.grant slot
  rv_window text ex
  simp only [h.stack]
  refine putCode text ex (room 68) fun text => ?_
  rv_window text ex
  simp only [h.stack]
  refine putCode text ex (room 69) fun text => ?_
  rv_window text ex
  simp only [h.stack]
  refine putCode text ex (room 70) fun text => ?_
  rv_window text ex
  simp only [h.stack]
  refine putCode text ex (room 71) fun _ => ?_
  refine ⟨_, .refl, by dsimp only; decide, h.stack, h.thread, ?_, h.short⟩
  dsimp only
  have all := spillAt (m := s.mem) (sp := sp) 68 (x := 0) (b0 := 0) (b1 := 0) (b2 := 0) (b3 := 0)
    rfl rfl rfl rfl
  erw [all]
  exact (h.seat.save (x := 0) 68 4 (of_decide_eq_true rfl) (by decide) (by dsimp only; decide)
    (by dsimp only; decide) (slot_four _ _ _)).forget fun _ => .tail _

/-- The function writes the output index of the same input. -/
theorem prevsIndex (code : Linked p I start (prevs, btcdRV64HashPrevOuts))
    (h : OnPrevs p H sp g depth I start (prevs + 160)
      ((120, 8, row) :: (168, 8, at_) :: (104, 8, word k) :: prevsFields link n) cost size msg s)
    (cell : DataAccess p.readable (row + 32) 4) {vout : Word}
    (value : ∀ m, GoFrame p H ⟨sp, depth, 224⟩ g I start m → readLE m (row + 32) 4 = vout) :
    CheckedArrives p s fun u =>
      OnPrevs p H sp g depth I start btcdRV64BufferWriteTrampolineBase
        ((68, 4, vout &&& 0xffffffff) :: (168, 8, at_) :: (104, 8, word k) :: prevsFields link n)
        cost size msg u ∧ u.regs 1 = prevs + 206 ∧ u.regs 10 = sp + word 128 ∧
        u.regs 11 = sp + word 68 ∧ u.regs 12 = 4 ∧ u.regs 13 = 4 := by
  refine from_pc h.pc ?_
  have frame := h.seat.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have room (off : Nat) (slot : Slot 224 (word off) 1 := by decide) :
      DataAccess p.writable (sp + word off) 1 := frame.grant slot
  have a0 : readLE s.mem (sp + 120) 8 = row := h.know (120, 8, _) (.head _)
  rv_window text ex
  simp only [h.stack, a0, value _ frame]
  refine ⟨h.get (by decide), cell, putCode text ex (room 68) fun text => ?_⟩
  rv_window text ex
  simp only [h.stack]
  refine putCode text ex (room 69) fun text => ?_
  rv_window text ex
  simp only [h.stack]
  refine putCode text ex (room 70) fun text => ?_
  rv_window text ex
  simp only [h.stack]
  refine putCode text ex (room 71) fun text => ?_
  rv_window text ex
  simp only [h.stack]
  refine ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, ?_, h.short⟩,
    by change _ + _ = _; decide, rfl, rfl, rfl, rfl⟩
  dsimp only
  erw [spillAt (m := s.mem) (sp := sp) 68 (x := vout) (by bv_decide) (by bv_decide)
    (by bv_decide) (by bv_decide)]
  exact (h.seat.save (x := vout &&& 0xffffffff) 68 4 (of_decide_eq_true rfl) (by decide)
    (by dsimp only; decide) (by dsimp only; decide) (slot_four _ _ _)).forget (by simp)

/-- The loop counter goes to the next input. -/
theorem prevsNext {vout : Word} (code : Linked p I start (prevs, btcdRV64HashPrevOuts))
    (h : OnPrevs p H sp g depth I start (prevs + 206)
      ((68, 4, vout) :: (168, 8, at_) :: (104, 8, word k) :: prevsFields link n)
      cost size msg s) :
    CheckedArrives p s fun u =>
      OnPrevs p H sp g depth I start (prevs + 224) (prevsFields link n) cost size msg u ∧
        u.regs 5 = sp + word 128 ∧ u.regs 6 = at_ + 8 ∧ u.regs 8 = word (k + 1) ∧
        u.regs 7 = n := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 168) 8 = at_ := h.know (168, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 104) 8 = word k := h.know (104, 8, _) (.tail _ (.tail _ (.head _)))
  have a2 : readLE s.mem (sp + 112) 8 = n := h.know (112, 8, _) (by simp)
  rv_until text ex 224
  simp only [h.stack, a0, a1, a2]
  exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, h.seat.forget (by simp), h.short⟩, rfl, rfl,
    (BitVec.ofNat_add k 1).symm, rfl⟩

/-- After the last input the function passes the bytes of the buffer to Sum256. -/
theorem prevsMessage {ptr room : Word} (code : Linked p I start (prevs, btcdRV64HashPrevOuts))
    (h : OnPrevs p H sp g depth I start (prevs + 224) (prevsFields link n) cost size msg s)
    (r8 : s.regs 8 = n) (r7 : s.regs 7 = n)
    (buffer : FrameBuffer p H ⟨sp, depth, 224⟩ I start 128 ptr room msg s.mem) :
    CheckedArrives p s fun u =>
      InPrevs p H sp g depth I start start btcdRV64Sha256TrampolineBase [(0, 8, link)] cost u ∧
        FrameBuffer p H ⟨sp, depth, 224⟩ I start 128 ptr room msg u.mem ∧
        u.regs 1 = prevs + 268 ∧ u.regs 10 = ptr ∧ u.regs 11 = word msg.length ∧
        u.regs 12 = room := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have base : readLE s.mem (sp + 128) 8 = _ := buffer.2.base
  have ⟨w1, w2, w3⟩ := headerWords buffer
  have len : readLE s.mem (sp + 136) 8 = _ := w1
  have roomy : readLE s.mem (sp + 144) 8 = _ := w2
  have unread : readLE s.mem (sp + 152) 8 = _ := w3
  rv_window text ex
  rw [ite_eq_right (by rw [r8, r7, decide_eq_true_iff]; exact lt_irrefl _)]
  rv_window text ex
  simp only [h.stack, len, unread]
  refine ⟨h.get (by decide), h.get (by decide), ?_⟩
  rw [ite_eq_right (by simp)]
  rv_window text ex
  simp only [h.stack, base, roomy]
  refine ⟨h.get (by decide), h.get (by decide), _, .refl, ⟨by dsimp only; decide, h.stack,
    h.thread, h.seat.locals.forget (by simp)⟩, buffer, by change _ + _ = _; decide, ?_,
    BitVec.sub_zero _, BitVec.sub_zero _⟩
  change ptr + (0 &&& _) = ptr
  simp

/-- The function copies the hash to its frame and to the result area, and
returns. -/
theorem prevsReturn (code : Linked p I start (prevs, btcdRV64HashPrevOuts))
    (h : InPrevs p H sp g depth I start start (prevs + 268) [(0, 8, link)] cost s)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + word 176 ∧ u.regs 27 = g ∧
      ShaReply.argument u.mem (sp + word 184) 32 = ShaReply.argument s.mem (sp + word 8) 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 224⟩ g I start start prevsArea [] cost u.mem := by
  exact copyHash h code even (b1 := prevs + 278) (a2 := prevs + 350) (b2 := prevs + 360)
    (a3 := prevs + 432) (i := 72) (by steer 278)
    (code.part 278 (by decide) (by decide) (by decide +kernel)) (by steer 360)
    (code.part 360 (by decide) (by decide) (by decide +kernel)) (by leave)

end BtcLean.Impl.ISA.RV64.SigHashes
