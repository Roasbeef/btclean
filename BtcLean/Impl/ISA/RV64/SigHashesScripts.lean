import BtcLean.Impl.ISA.RV64.SigHashesTools

/-!
  # The blocks of btcd's hash of all spent scripts on RV64

  calcHashInputScripts allocates a buffer, calls WriteVarBytes for the script
  of each spent output, and passes the bytes to Sum256. Each block between two
  calls is symbolic.

  Checked claims:
  * Each block sets the argument registers of the call that follows it.
  * The loop passes the scripts in the order of the inputs.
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
abbrev locks : Word := btcdRV64HashInputScriptsBase

/-- The parts of the stack that the function may change: its frame, and the
result and the spill slots of the caller. -/
abbrev locksArea : List (Nat × Nat) := [(0, 120), (128, 64)]

/-- The words that the loop keeps: the number of inputs, the slice of the spent
outputs, the buffer and the link. -/
abbrev locksFields (link n table len o : Word) : Fields :=
  [(104, 8, n), (168, 8, table), (176, 8, len), (112, 8, o), (0, 8, link)]

/-- The words that the function keeps before the loop. -/
abbrev locksArgs (link tx table len : Word) : Fields :=
  [(176, 8, len), (168, 8, table), (160, 8, tx), (0, 8, link)]

/-- The state of the function in its frame. -/
abbrev InLocks := ReadyIn 192 locksArea

/-- The state of the function with its buffer. -/
abbrev OnLocks := StageIn 192 locksArea

variable {p : Permissions} {H : GoHeap} {S sp g link tx o n table len row : Word}
  {D depth cost size k : Nat} {I : Word → Prop} {start : Memory} {s : State} {msg : List UInt8}

/-- The prologue saves the link and the arguments. -/
theorem locksEnter (code : Linked p I start (locks, btcdRV64HashInputScripts))
    (h : GoLocals writerAssert p H ⟨S, D, 72⟩ g I start start [(8, 64)] [] 0 s.mem)
    (deep : 120 ≤ D) (pc : s.pc = locks) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (r10 : s.regs 10 = tx) (r11 : s.regs 11 = table)
    (r12 : s.regs 12 = len) :
    CheckedArrives p s fun u =>
      InLocks p H (S - word 120) g (D - 120) I start start (locks + 56)
        (locksArgs link tx table len) 0 u ∧
        u.regs 5 = S - word 120 + word 128 ∧ u.regs 6 = S - word 120 + word 128 + 32 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 120, D - 120, 192⟩ g I start start locksArea []
      0 s.mem := h.deeper (k := 120) deep rfl
  have base : S + -120 = S - word 120 := (BitVec.sub_eq_add_neg _ _).symm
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
  refine put seat code 160 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [r11]
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  simp only [r12]
  refine put seat code 176 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_until text ex 56
  exact ⟨_, .refl, ⟨rfl, rfl, thread, seat⟩, rfl, rfl⟩

/-- The function asks for a buffer. -/
theorem locksAsk (code : Linked p I start (locks, btcdRV64HashInputScripts))
    (h : InLocks p H sp g depth I start start (locks + 56 + 38) (locksArgs link tx table len)
      cost s) :
    CheckedArrives p s fun u =>
      InLocks p H sp g depth I start start btcdRV64NewObjectTrampolineBase
        (locksArgs link tx table len) cost u ∧ u.regs 1 = locks + 106 ∧
        u.regs 10 = GoType.buffer.base := by
  refine from_pc (h.pc.trans (by decide : locks + 56 + 38 = locks + 94)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl,
    by change _ + _ = _; decide, by change _ + _ = _; decide⟩

/-- The function reads the number of the inputs and starts the loop. -/
theorem locksLoad (code : Linked p I start (locks, btcdRV64HashInputScripts))
    (h : OnLocks p H sp g depth I start o (locks + 106) (locksArgs link tx table len)
      cost size msg s) (arg : s.regs 10 = o)
    (cell : DataAccess p.readable (tx + 16) 8)
    (count : ∀ m, GoFrame p H ⟨sp, depth, 192⟩ g I start m → readLE m (tx + 16) 8 = n) :
    CheckedArrives p s fun u =>
      OnLocks p H sp g depth I start o (locks + 174) (locksFields link n table len o)
        cost size msg u ∧ u.regs 10 = o ∧ u.regs 6 = word 0 ∧ u.regs 5 = n := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack, arg]
  refine keep h.seat code 112 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have t0 : readLE m0 (sp + 160) 8 = tx := seat.locals.holds (160, 8, _) (by simp)
  have t1 := count _ seat.locals.frame
  rv_window text ex
  simp only [h.stack, t0, t1]
  refine ⟨load seat (by decide), cell, keep seat code 104 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.forget (by simp), h.short⟩,
    arg, rfl, rfl⟩

/-- The function writes the next script. -/
theorem locksTest {ptr count room : Word}
    (code : Linked p I start (locks, btcdRV64HashInputScripts))
    (h : OnLocks p H sp g depth I start o (locks + 174) (locksFields link n table len o)
      cost size msg s)
    (r10 : s.regs 10 = o) (r6 : s.regs 6 = word k) (r5 : s.regs 5 = n)
    (few : n.toNat < 2 ^ 63) (lt : k < n.toNat) (inside : k < len.toNat)
    (cell : DataAccess p.readable (table + word (8 * k)) 8 ∧
      ∀ m, GoFrame p H ⟨sp, depth, 192⟩ g I start m → readLE m (table + word (8 * k)) 8 = row)
    (first : DataAccess p.readable (row + 8) 8 ∧
      ∀ m, GoFrame p H ⟨sp, depth, 192⟩ g I start m → readLE m (row + 8) 8 = ptr)
    (second : DataAccess p.readable (row + 16) 8 ∧
      ∀ m, GoFrame p H ⟨sp, depth, 192⟩ g I start m → readLE m (row + 16) 8 = count)
    (third : DataAccess p.readable (row + 24) 8 ∧
      ∀ m, GoFrame p H ⟨sp, depth, 192⟩ g I start m → readLE m (row + 24) 8 = room) :
    CheckedArrives p s fun u =>
      OnLocks p H sp g depth I start o btcdRV64WriteVarBytesBase
        ((96, 8, word k) :: locksFields link n table len o) cost size msg u ∧
        u.regs 1 = locks + 164 ∧ u.regs 10 = btcdRV64WriterITabBase ∧ u.regs 11 = o ∧
        u.regs 12 = 0 ∧ u.regs 13 = ptr ∧ u.regs 14 = count ∧ u.regs 15 = room := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 176) 8 = len := h.know (176, 8, _) (by simp)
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
  have a1 : readLE m0 (sp + 168) 8 = table := seat.locals.holds (168, 8, _) (by simp)
  have f0 := seat.locals.frame
  rv_window text ex
  simp only [h.stack, r6, a1, eightfold, BitVec.add_comm (word (8 * k)) table, cell.2 _ f0,
    first.2 _ f0, second.2 _ f0, third.2 _ f0]
  refine ⟨load seat (by decide), cell.1, first.1, second.1, third.1, _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩,
    by change _ + _ = _; decide, by change _ + _ = _; decide, r10, rfl, rfl, rfl, rfl⟩

/-- The loop counter goes to the next script. -/
theorem locksNext (code : Linked p I start (locks, btcdRV64HashInputScripts))
    (h : OnLocks p H sp g depth I start o (locks + 164)
      ((96, 8, word k) :: locksFields link n table len o) cost size msg s) :
    CheckedArrives p s fun u =>
      OnLocks p H sp g depth I start o (locks + 174) (locksFields link n table len o) cost size msg
        u ∧ u.regs 10 = o ∧ u.regs 6 = word (k + 1) ∧ u.regs 5 = n := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a1 : readLE s.mem (sp + 96) 8 = word k := h.know (96, 8, _) (.head _)
  have a2 : readLE s.mem (sp + 104) 8 = n := h.know (104, 8, _) (.tail _ (.head _))
  have a3 : readLE s.mem (sp + 112) 8 = o := h.know (112, 8, _) (by simp)
  rv_until text ex 174
  simp only [h.stack, a1, a2, a3]
  exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, h.seat.forget (by simp), h.short⟩, rfl,
    (BitVec.ofNat_add k 1).symm, rfl⟩

/-- After the last script the function passes the bytes of the buffer to Sum256. -/
theorem locksMessage {ptr room : Word} (code : Linked p I start (locks, btcdRV64HashInputScripts))
    (h : OnLocks p H sp g depth I start o (locks + 174) (locksFields link n table len o)
      cost size msg s)
    (r10 : s.regs 10 = o) (r6 : s.regs 6 = n) (r5 : s.regs 5 = n)
    (buffer : GoBuffer p H ⟨sp, depth, 192⟩ I start o ptr room msg s.mem) :
    CheckedArrives p s fun u =>
      InLocks p H sp g depth I start start btcdRV64Sha256TrampolineBase [(0, 8, link)] cost u ∧
        GoBuffer p H ⟨sp, depth, 192⟩ I start o ptr room msg u.mem ∧
        u.regs 1 = locks + 234 ∧ u.regs 10 = ptr ∧ u.regs 11 = word msg.length ∧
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
theorem locksReturn (code : Linked p I start (locks, btcdRV64HashInputScripts))
    (h : InLocks p H sp g depth I start start (locks + 234) [(0, 8, link)] cost s)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + word 120 ∧ u.regs 27 = g ∧
      ShaReply.argument u.mem (sp + word 128) 32 = ShaReply.argument s.mem (sp + word 8) 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 192⟩ g I start start locksArea [] cost u.mem := by
  exact copyHash h code even (b1 := locks + 244) (a2 := locks + 316) (b2 := locks + 326)
    (a3 := locks + 398) (i := 64) (by steer 244)
    (code.part 244 (by decide) (by decide) (by decide +kernel)) (by steer 326)
    (code.part 326 (by decide) (by decide) (by decide +kernel)) (by leave)

end BtcLean.Impl.ISA.RV64.SigHashes
