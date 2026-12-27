import BtcLean.Impl.ISA.RV64.SigHashesTools

/-!
  # The blocks of btcd's hash of all spent amounts on RV64

  calcHashInputAmounts allocates a buffer, calls binary.Write for the amount of
  each spent output, and passes the bytes to Sum256. Each block between two
  calls is symbolic.

  Checked claims:
  * Each block sets the argument registers of the call that follows it.
  * The loop passes the amounts in the order of the inputs.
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
abbrev amts : Word := btcdRV64HashInputAmountsBase

/-- The parts of the stack that the function may change: its frame, and the
result and the spill slots of the caller. -/
abbrev amtsArea : List (Nat × Nat) := [(0, 128), (136, 64)]

/-- The words that the loop keeps: the number of inputs, the slice of the spent
outputs, the buffer and the link. -/
abbrev amtsFields (link n table len o : Word) : Fields :=
  [(104, 8, n), (176, 8, table), (184, 8, len), (120, 8, o), (0, 8, link)]

/-- The words that the function keeps before the loop. -/
abbrev amtsArgs (link tx table len : Word) : Fields :=
  [(184, 8, len), (176, 8, table), (168, 8, tx), (0, 8, link)]

/-- The state of the function in its frame. -/
abbrev InAmts := ReadyIn 200 amtsArea

/-- The state of the function with its buffer. -/
abbrev OnAmts := StageIn 200 amtsArea

variable {p : Permissions} {H : GoHeap} {S sp g link tx o n table len row : Word}
  {D depth cost size k : Nat} {I : Word → Prop} {start : Memory} {s : State} {msg : List UInt8}

/-- The prologue saves the link and the arguments. -/
theorem amtsEnter (code : Linked p I start (amts, btcdRV64HashInputAmounts))
    (h : GoLocals writerAssert p H ⟨S, D, 72⟩ g I start start [(8, 64)] [] 0 s.mem)
    (deep : 128 ≤ D) (pc : s.pc = amts) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (r10 : s.regs 10 = tx) (r11 : s.regs 11 = table)
    (r12 : s.regs 12 = len) :
    CheckedArrives p s fun u =>
      InAmts p H (S - word 128) g (D - 128) I start start (amts + 54)
        (amtsArgs link tx table len) 0 u ∧
        u.regs 5 = S - word 128 + word 136 ∧ u.regs 6 = S - word 128 + word 136 + 32 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 128, D - 128, 200⟩ g I start start amtsArea []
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
  simp only [r10]
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [r11]
  refine put seat code 176 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  simp only [r12]
  refine put seat code 184 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_until text ex 54
  exact ⟨_, .refl, ⟨rfl, rfl, thread, seat⟩, rfl, rfl⟩

/-- The function asks for a buffer. -/
theorem amtsAsk (code : Linked p I start (amts, btcdRV64HashInputAmounts))
    (h : InAmts p H sp g depth I start start (amts + 54 + 38) (amtsArgs link tx table len)
      cost s) :
    CheckedArrives p s fun u =>
      InAmts p H sp g depth I start start btcdRV64NewObjectTrampolineBase
        (amtsArgs link tx table len) cost u ∧ u.regs 1 = amts + 104 ∧
        u.regs 10 = GoType.buffer.base := by
  refine from_pc (h.pc.trans (by decide : amts + 54 + 38 = amts + 92)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl,
    by change _ + _ = _; decide, by change _ + _ = _; decide⟩

/-- The function reads the number of the inputs and starts the loop. -/
theorem amtsLoad (code : Linked p I start (amts, btcdRV64HashInputAmounts))
    (h : OnAmts p H sp g depth I start o (amts + 104) (amtsArgs link tx table len)
      cost size msg s) (arg : s.regs 10 = o)
    (cell : DataAccess p.readable (tx + 16) 8)
    (count : ∀ m, GoFrame p H ⟨sp, depth, 200⟩ g I start m → readLE m (tx + 16) 8 = n) :
    CheckedArrives p s fun u =>
      OnAmts p H sp g depth I start o (amts + 190) (amtsFields link n table len o)
        cost size msg u ∧ u.regs 10 = o ∧ u.regs 6 = word 0 ∧ u.regs 5 = n := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack, arg]
  refine keep h.seat code 120 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have t0 : readLE m0 (sp + 168) 8 = tx := seat.locals.holds (168, 8, _) (by simp)
  have t1 := count _ seat.locals.frame
  rv_window text ex
  simp only [h.stack, t0, t1]
  refine ⟨load seat (by decide), cell, keep seat code 104 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.forget (by simp), h.short⟩,
    arg, rfl, rfl⟩

/-- The function writes the next amount. -/
theorem amtsTest {amount : Word} (code : Linked p I start (amts, btcdRV64HashInputAmounts))
    (h : OnAmts p H sp g depth I start o (amts + 190) (amtsFields link n table len o)
      cost size msg s)
    (r10 : s.regs 10 = o) (r6 : s.regs 6 = word k) (r5 : s.regs 5 = n)
    (few : n.toNat < 2 ^ 63) (lt : k < n.toNat) (inside : k < len.toNat)
    (cell : DataAccess p.readable (table + word (8 * k)) 8 ∧
      ∀ m, GoFrame p H ⟨sp, depth, 200⟩ g I start m → readLE m (table + word (8 * k)) 8 = row)
    (value : DataAccess p.readable row 8 ∧
      ∀ m, GoFrame p H ⟨sp, depth, 200⟩ g I start m → readLE m row 8 = amount) :
    CheckedArrives p s fun u =>
      OnAmts p H sp g depth I start o btcdRV64BinaryWriteTrampolineBase
        ((112, 8, amount) :: (96, 8, word k) :: amtsFields link n table len o) cost size msg u ∧
        u.regs 1 = amts + 180 ∧ u.regs 10 = btcdRV64WriterITabBase ∧ u.regs 11 = o ∧
        u.regs 12 = btcdRV64LittleEndianITabBase ∧ u.regs 13 = btcdRV64ZeroBase ∧
        u.regs 14 = int64Type.1 ∧ u.regs 15 = sp + word 112 := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 184) 8 = len := h.know (184, 8, _) (by simp)
  have wk : (word k).toNat = k := Nat.mod_eq_of_lt (by omega)
  rv_window text ex
  rw [ite_eq_right (by
    rw [r6, r5, decide_eq_true_iff, Int.not_le, counter few lt.le]; exact lt)]
  rv_window text ex
  simp only [h.stack, a0]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_left (by rw [r6, decide_eq_true_iff, wk]; exact inside)]
  rv_window text ex
  simp only [h.stack, r6]
  refine keep h.seat code 96 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have a1 : readLE m0 (sp + 176) 8 = table := seat.locals.holds (176, 8, _) (by simp)
  have f0 := seat.locals.frame
  rv_window text ex
  simp only [h.stack, r6, a1, eightfold, BitVec.add_comm (word (8 * k)) table, cell.2 _ f0,
    value.2 _ f0]
  refine ⟨load seat (by decide), cell.1, value.1, keep seat code 112 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  rv_window text ex
  simp only [h.stack]
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩,
    by change _ + _ = _; decide, by change _ + _ = _; decide, r10,
    by change _ + _ = _; decide, by change _ + _ = _; decide, by change _ + _ = _; decide, rfl⟩

/-- The loop counter goes to the next amount. -/
theorem amtsNext {amount : Word} (code : Linked p I start (amts, btcdRV64HashInputAmounts))
    (h : OnAmts p H sp g depth I start o (amts + 180)
      ((112, 8, amount) :: (96, 8, word k) :: amtsFields link n table len o) cost size msg s) :
    CheckedArrives p s fun u =>
      OnAmts p H sp g depth I start o (amts + 190) (amtsFields link n table len o) cost size msg
        u ∧ u.regs 10 = o ∧ u.regs 6 = word (k + 1) ∧ u.regs 5 = n := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a1 : readLE s.mem (sp + 96) 8 = word k := h.know (96, 8, _) (.tail _ (.head _))
  have a2 : readLE s.mem (sp + 104) 8 = n := h.know (104, 8, _) (.tail _ (.tail _ (.head _)))
  have a3 : readLE s.mem (sp + 120) 8 = o := h.know (120, 8, _) (by simp)
  rv_until text ex 190
  simp only [h.stack, a1, a2, a3]
  exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, h.seat.forget (by simp), h.short⟩, rfl,
    (BitVec.ofNat_add k 1).symm, rfl⟩

/-- After the last amount the function passes the bytes of the buffer to Sum256. -/
theorem amtsMessage {ptr room : Word} (code : Linked p I start (amts, btcdRV64HashInputAmounts))
    (h : OnAmts p H sp g depth I start o (amts + 190) (amtsFields link n table len o)
      cost size msg s)
    (r10 : s.regs 10 = o) (r6 : s.regs 6 = n) (r5 : s.regs 5 = n)
    (buffer : GoBuffer p H ⟨sp, depth, 200⟩ I start o ptr room msg s.mem) :
    CheckedArrives p s fun u =>
      InAmts p H sp g depth I start start btcdRV64Sha256TrampolineBase [(0, 8, link)] cost u ∧
        GoBuffer p H ⟨sp, depth, 200⟩ I start o ptr room msg u.mem ∧
        u.regs 1 = amts + 250 ∧ u.regs 10 = ptr ∧ u.regs 11 = word msg.length ∧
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
  rw [ite_eq_left (by rw [r6, r5, decide_eq_true_iff])]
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
theorem amtsReturn (code : Linked p I start (amts, btcdRV64HashInputAmounts))
    (h : InAmts p H sp g depth I start start (amts + 250) [(0, 8, link)] cost s)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + word 128 ∧ u.regs 27 = g ∧
      ShaReply.argument u.mem (sp + word 136) 32 = ShaReply.argument s.mem (sp + word 8) 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 200⟩ g I start start amtsArea [] cost u.mem := by
  exact copyHash h code even (b1 := amts + 260) (a2 := amts + 332) (b2 := amts + 342)
    (a3 := amts + 414) (i := 64) (by steer 260)
    (code.part 260 (by decide) (by decide) (by decide +kernel)) (by steer 342)
    (code.part 342 (by decide) (by decide) (by decide +kernel)) (by leave)

end BtcLean.Impl.ISA.RV64.SigHashes
