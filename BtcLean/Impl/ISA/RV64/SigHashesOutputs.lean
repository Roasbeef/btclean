import BtcLean.Impl.ISA.RV64.SigHashesTools

/-!
  # The blocks of btcd's hash of all outputs on RV64

  calcHashOutputs allocates a buffer, calls WriteTxOut for each output, and
  passes the bytes to Sum256. Each block between two calls is symbolic.

  Checked claims:
  * Each block sets the argument registers of the call that follows it.
  * The loop passes the outputs in the order of the transaction.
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
abbrev outs : Word := btcdRV64HashOutputsBase

/-- The parts of the stack that the function may change: its frame, and the
result and the spill slot of the caller. -/
abbrev outsArea : List (Nat × Nat) := [(0, 128), (136, 40)]

/-- The words that the loop keeps: the number of outputs, the buffer and the
link. -/
abbrev outsFields (link n o : Word) : Fields := [(104, 8, n), (120, 8, o), (0, 8, link)]

/-- The state of the function in its frame. -/
abbrev InOuts := ReadyIn 176 outsArea

/-- The state of the function with its buffer. -/
abbrev OnOuts := StageIn 176 outsArea

variable {p : Permissions} {H : GoHeap} {S sp g link tx o n at_ : Word}
  {D depth cost size k : Nat} {I : Word → Prop} {start : Memory} {s : State} {msg : List UInt8}

/-- The prologue saves the link and the argument. -/
theorem outsEnter (code : Linked p I start (outs, btcdRV64HashOutputs))
    (h : GoLocals writerAssert p H ⟨S, D, 48⟩ g I start start [(8, 40)] [] 0 s.mem)
    (deep : 128 ≤ D) (pc : s.pc = outs) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (arg : s.regs 10 = tx) :
    CheckedArrives p s fun u =>
      InOuts p H (S - word 128) g (D - 128) I start start (outs + 38)
        [(168, 8, tx), (0, 8, link)] 0 u ∧
        u.regs 5 = S - word 128 + word 136 ∧ u.regs 6 = S - word 128 + word 136 + 32 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 128, D - 128, 176⟩ g I start start outsArea []
      0 s.mem := h.deeper (k := 128) deep rfl
  have base : S + -128 = S - word 128 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  simp only [arg]
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_until text ex 38
  exact ⟨_, .refl, ⟨rfl, rfl, thread, seat⟩, rfl, rfl⟩

/-- The function asks for a buffer. -/
theorem outsAsk (code : Linked p I start (outs, btcdRV64HashOutputs))
    (h : InOuts p H sp g depth I start start (outs + 38 + 38) [(168, 8, tx), (0, 8, link)]
      cost s) :
    CheckedArrives p s fun u =>
      InOuts p H sp g depth I start start btcdRV64NewObjectTrampolineBase
        [(168, 8, tx), (0, 8, link)] cost u ∧ u.regs 1 = outs + 88 ∧
        u.regs 10 = GoType.buffer.base := by
  refine from_pc (h.pc.trans (by decide : outs + 38 + 38 = outs + 76)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl,
    by change _ + _ = _; decide, by change _ + _ = _; decide⟩

/-- The function reads the table of the outputs and starts the loop. -/
theorem outsLoad (code : Linked p I start (outs, btcdRV64HashOutputs))
    (h : OnOuts p H sp g depth I start o (outs + 88) [(168, 8, tx), (0, 8, link)]
      cost size msg s) (arg : s.regs 10 = o) (whole : Tx p I start tx) :
    CheckedArrives p s fun u =>
      OnOuts p H sp g depth I start o (outs + 150)
        (outsFields link (readLE start (tx + 40) 8) o) cost size msg u ∧ u.regs 10 = o ∧
        u.regs 7 = word 0 ∧ u.regs 5 = readLE start (tx + 40) 8 ∧
        u.regs 6 = readLE start (tx + 32) 8 := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack, arg]
  refine keep h.seat code 120 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have t0 : readLE m0 (sp + 168) 8 = tx := seat.locals.holds (168, 8, _) (by simp)
  obtain ⟨g0, t1⟩ := whole.field seat.locals.frame 32 (by decide) (by decide)
  obtain ⟨g1, t2⟩ := whole.field seat.locals.frame 40 (by decide) (by decide)
  rv_window text ex
  simp only [h.stack, t0]
  erw [t1, t2]
  refine ⟨load seat (by decide), g0, g1, keep seat code 104 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.forget (by simp), h.short⟩,
    arg, rfl, rfl, rfl⟩

/-- The function writes the next output. -/
theorem outsTest {row : Word} (code : Linked p I start (outs, btcdRV64HashOutputs))
    (h : OnOuts p H sp g depth I start o (outs + 150) (outsFields link n o) cost size msg s)
    (r10 : s.regs 10 = o) (r7 : s.regs 7 = word k) (r5 : s.regs 5 = n) (r6 : s.regs 6 = at_)
    (few : n.toNat < 2 ^ 63) (lt : k < n.toNat)
    (cell : DataAccess p.readable at_ 8 ∧ ∀ m, GoFrame p H ⟨sp, depth, 176⟩ g I start m →
      readLE m at_ 8 = row) :
    CheckedArrives p s fun u =>
      OnOuts p H sp g depth I start o btcdRV64WriteTxOutBase
        ((112, 8, at_) :: (96, 8, word k) :: outsFields link n o) cost size msg u ∧
        u.regs 1 = outs + 134 ∧ u.regs 10 = btcdRV64WriterITabBase ∧ u.regs 11 = o ∧
        u.regs 12 = 0 ∧ u.regs 13 = 0 ∧ u.regs 14 = row := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_left (by rw [r7, r5, decide_eq_true_iff, counter few lt.le]; exact lt)]
  rv_window text ex
  simp only [h.stack, r7]
  refine keep h.seat code 96 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, r6]
  refine keep seat code 112 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [r6, cell.2 _ seat.locals.frame]
  exact ⟨cell.1, _, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩,
    by change _ + _ = _; decide, by change _ + _ = _; decide, r10, rfl, rfl, rfl⟩

/-- The loop counter goes to the next output. -/
theorem outsNext (code : Linked p I start (outs, btcdRV64HashOutputs))
    (h : OnOuts p H sp g depth I start o (outs + 134)
      ((112, 8, at_) :: (96, 8, word k) :: outsFields link n o) cost size msg s) :
    CheckedArrives p s fun u =>
      OnOuts p H sp g depth I start o (outs + 150) (outsFields link n o) cost size msg u ∧
        u.regs 10 = o ∧ u.regs 7 = word (k + 1) ∧ u.regs 5 = n ∧ u.regs 6 = at_ + 8 := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 112) 8 = at_ := h.know (112, 8, _) (.head _)
  have a1 : readLE s.mem (sp + 96) 8 = word k := h.know (96, 8, _) (.tail _ (.head _))
  have a2 : readLE s.mem (sp + 104) 8 = n := h.know (104, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 120) 8 = o := h.know (120, 8, _) (by simp)
  rv_until text ex 150
  simp only [h.stack, a0, a1, a2, a3]
  exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, h.seat.forget (by simp), h.short⟩, rfl,
    (BitVec.ofNat_add k 1).symm, rfl, rfl⟩

/-- After the last output the function passes the bytes of the buffer to Sum256. -/
theorem outsMessage {ptr room : Word} (code : Linked p I start (outs, btcdRV64HashOutputs))
    (h : OnOuts p H sp g depth I start o (outs + 150) (outsFields link n o) cost size msg s)
    (r10 : s.regs 10 = o) (r7 : s.regs 7 = n) (r5 : s.regs 5 = n)
    (buffer : GoBuffer p H ⟨sp, depth, 176⟩ I start o ptr room msg s.mem) :
    CheckedArrives p s fun u =>
      InOuts p H sp g depth I start start btcdRV64Sha256TrampolineBase [(0, 8, link)] cost u ∧
        GoBuffer p H ⟨sp, depth, 176⟩ I start o ptr room msg u.mem ∧
        u.regs 1 = outs + 200 ∧ u.regs 10 = ptr ∧ u.regs 11 = word msg.length ∧
        u.regs 12 = room := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have base := buffer.holds.base
  have len := buffer.holds.size
  have roomy := buffer.holds.room
  have unread := buffer.holds.unread
  rv_window text ex
  rw [ite_eq_right (by rw [r7, r5, decide_eq_true_iff]; exact lt_irrefl _)]
  rv_window text ex
  simp only [r10, len, unread]
  refine ⟨header buffer 8 (by decide) (by decide), header buffer 24 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simp)]
  rv_window text ex
  simp only [r10, base, roomy]
  refine ⟨header buffer 16 (by decide) (by decide),
    by simpa [word] using header buffer 0 (by decide) (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, h.seat.locals.forget (by simp)⟩, buffer,
    by change _ + _ = _; decide, ?_, BitVec.sub_zero _, BitVec.sub_zero _⟩
  change ptr + (0 &&& _) = ptr
  simp

/-- The function copies the hash to its frame and to the result area, and
returns. -/
theorem outsReturn (code : Linked p I start (outs, btcdRV64HashOutputs))
    (h : InOuts p H sp g depth I start start (outs + 200) [(0, 8, link)] cost s)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + word 128 ∧ u.regs 27 = g ∧
      ShaReply.argument u.mem (sp + word 136) 32 = ShaReply.argument s.mem (sp + word 8) 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 176⟩ g I start start outsArea [] cost u.mem := by
  exact copyHash h code even (b1 := outs + 210) (a2 := outs + 282) (b2 := outs + 292)
    (a3 := outs + 364) (i := 64) (by steer 210)
    (code.part 210 (by decide) (by decide) (by decide +kernel)) (by steer 292)
    (code.part 292 (by decide) (by decide) (by decide +kernel)) (by leave)

end BtcLean.Impl.ISA.RV64.SigHashes
