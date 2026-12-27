import BtcLean.Impl.ISA.X86.SigHashesFrame

/-!
  # The blocks of btcd's hash of all outpoints on x86-64

  calcHashPrevOuts keeps its buffer in its frame. For each input it appends the
  32 bytes of the transaction identifier and the four bytes of the output
  index, and at the end it passes the bytes to Sum256. Each block between two
  calls is symbolic.

  Checked claims:
  * Each block sets the argument registers of the call that follows it.
  * The loop passes the inputs in the order of the transaction.
  * The last block returns the hash in the result area.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev prevs : Word := btcdAMD64HashPrevOutsBase

/-- The parts of the stack that the function may change: its frame, and the
result and the spill slot above the return address. -/
abbrev prevsArea : List (Nat × Nat) := [(0, 184), (184, 40)]

/-- The words that the loop keeps: the number of inputs and their table. -/
abbrev prevsFields (link n table : Word) : Fields :=
  [(104, 8, n), (160, 8, table), (176, 8, link)]

/-- The state of the function in its frame. -/
abbrev InPrevs := ReadyIn 224 prevsArea

/-- The state of the function with its buffer. -/
abbrev OnPrevs := FrameStage 224 prevsArea 120

variable {p : Permissions} {H : GoHeap} {S sp g link tx n table row : Word}
  {D depth cost size k : Nat} {I : Word → Prop} {start : Memory} {s : State} {msg : List UInt8}

/-- The prologue clears the result area and the buffer, and reads the table of
the inputs. -/
theorem prevsEnter (user : Canonical p) (code : Linked p I start (prevs, btcdAMD64HashPrevOuts))
    (h : GoLocals writerAssert p H ⟨S, D, 40⟩ g I start start [(0, 40)] [] 0 s.mem)
    (deep : 240 ≤ D) (call : Calls prevs link S g s) (arg : s.regs 0 = tx)
    (row : Span (fun x => p.readable x ∧ I x) (tx + 8) 16)
    (r0 : readLE start (tx + 8) 8 = table) (r1 : readLE start (tx + 16) 8 = n) :
    CheckedArrives p s fun u =>
      OnPrevs p H (S - word 184) g (D - 184) I start (Runs (prevs + 192) (S - word 184) g)
        (prevsFields link n table) 0 0 [] u ∧
        u.regs 0 = word 0 ∧ u.regs 2 = S - word 184 + word 120 ∧ u.regs 6 = table ∧
        u.regs 8 = n := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8 + -48).toNat = S.toNat - 56 := by
    rw [show S - 8 + -48 = S - word 56 by simp only [word]; bv_decide]
    exact StackArea.below_nat (by omega)
  have bp : S - 8 - 8 = S - word 184 + word 168 := by simp only [word]; bv_decide
  have base : S - word 184 + word 168 - 168 = S - word 184 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 184, D - 184, 224⟩ g I start start prevsArea
      [(176, 8, link)] 0 s.mem := opened call h 184 (by omega) rfl
  have g0 := row.field 0 8 (by decide)
  have g1 := row.field 8 8 (by decide)
  rw [show tx + 8 + word 0 = tx + 8 from BitVec.add_zero _] at g0
  rw [show tx + 8 + word 8 = tx + 16 by simp only [word]; bv_decide] at g1
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine Taproot.put user low code 168 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(176, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base]
  refine putPair user seat code 184 ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩ (by decide)
    fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 200 ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩ (by decide)
    fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putWords user seat code 120 (of_decide_eq_true rfl) (by decide) fun m4 seat _ text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putWords user seat code 136 (of_decide_eq_true rfl) (by decide) fun m5 seat _ text => ?_
  have z0 : s.regs 46 = 0 := run.low
  have z1 : s.regs 47 = 0 := run.high
  have seat := seat.forget (l' := [(136, 8, 0), (120, 8, 0), (128, 8, 0), (176, 8, link)])
    (by simp [z0, z1])
  x86_block text
  simp only [zeroAdd]
  refine putWords user seat code 144 (of_decide_eq_true rfl) (by decide) fun m6 seat _ text => ?_
  have seat := seat.forget (l' := [(120, 8, 0), (128, 8, 0), (136, 8, 0), (144, 8, 0),
    (176, 8, link)]) (by simp [z0, z1])
  have seat : FrameSeat writerAssert p H ⟨S - word 184, D - 184, 224⟩ g I start prevsArea 120
      [(176, 8, link)] 0 [] m6 := ⟨seat.forget (by simp), 0, 0, emptyBuffer
      fun i mem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl
        · exact seat.holds (120, 8, 0) (by simp)
        · exact seat.holds (128, 8, 0) (by simp)
        · exact seat.holds (136, 8, 0) (by simp)
        exact seat.holds (144, 8, 0) (by simp)⟩
  have t0 := (seat.locals.frame.read (g0.mono fun _ h => h.2)).trans r0
  x86_block text
  simp only [zeroAdd, arg, t0]
  refine ⟨user.read (g0.mono fun _ h => h.1),
    hold user seat code 160 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_⟩
  have t1 := (seat.locals.frame.read (g1.mono fun _ h => h.2)).trans r1
  x86_block text
  simp only [zeroAdd, arg, t1]
  refine ⟨user.read (g1.mono fun _ h => h.1),
    hold user seat code 104 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m8 seat text => ?_⟩
  x86_block text 192
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, seat,
    Nat.le_refl _⟩, rfl, rfl, rfl, rfl⟩

/-- The function writes the transaction identifier of the next input. -/
theorem prevsTest (user : Canonical p) (code : Linked p I start (prevs, btcdAMD64HashPrevOuts))
    (h : OnPrevs p H sp g depth I start (Runs (prevs + 192) sp g) (prevsFields link n table)
      cost size msg s)
    (deep : 8 ≤ depth) (r0 : s.regs 0 = word k) (r2 : s.regs 2 = sp + word 120)
    (r6 : s.regs 6 = table) (r8 : s.regs 8 = n) (few : n.toNat < 2 ^ 63) (lt : k < n.toNat)
    (cell : Span (fun x => p.readable x ∧ I x) (table + word (8 * k)) 8)
    (at_ : readLE start (table + word (8 * k)) 8 = row) (entry : Span p.readable row 1) :
    CheckedArrives p s fun u =>
      OnPrevs p H sp g depth I start (Calls btcdAMD64BufferWriteBase (prevs + 119) sp g)
        ((112, 8, row) :: (96, 8, word k) :: prevsFields link n table) cost size msg u ∧
        u.regs 0 = sp + word 120 ∧ u.regs 3 = row ∧ u.regs 1 = 32 ∧ u.regs 7 = 32 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_left (by rw [r0, r8, decide_eq_true_iff, counter few lt.le]; exact lt)]
  x86_block text
  simp only [zeroAdd, run.stack, r0]
  refine hold user h.seat code 96 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have shift : table + (word k <<< 3) = table + word (8 * k) := by rw [eightfold]
  have value := (seat.locals.frame.read (cell.mono fun _ h => h.2)).trans at_
  x86_block text
  simp only [zeroAdd, addZero, run.stack, r0, r6, shift, value]
  refine ⟨user.read (cell.mono fun _ h => h.1), hold user seat code 112 8 (of_decide_eq_true rfl)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, addZero, run.stack, r2]
  exact ⟨user.read entry, below user seat.locals.frame deep,
    by dsimp only; decide, _, .refl, FrameStage.asks seat deep h.short (enters% run) (by decide),
    rfl, rfl, rfl, rfl⟩

/-- The function writes the output index of the same input. -/
theorem prevsIndex {vout : Word} (user : Canonical p)
    (code : Linked p I start (prevs, btcdAMD64HashPrevOuts))
    (h : OnPrevs p H sp g depth I start (Runs (prevs + 119) sp g)
      ((112, 8, row) :: (96, 8, word k) :: prevsFields link n table) cost size msg s)
    (deep : 8 ≤ depth) (cell : Span (fun x => p.readable x ∧ I x) (row + 32) 4)
    (at_ : readLE start (row + 32) 4 = vout) :
    CheckedArrives p s fun u =>
      OnPrevs p H sp g depth I start (Calls btcdAMD64BufferWriteBase (prevs + 165) sp g)
        ((60, 4, vout) :: (96, 8, word k) :: prevsFields link n table) cost size msg u ∧
        u.regs 0 = sp + word 120 ∧ u.regs 3 = sp + word 60 ∧ u.regs 1 = 4 ∧ u.regs 7 = 4 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack]
  refine hold (x := 0) user h.seat code 60 4 (of_decide_eq_true rfl) (by decide)
    (fun _ => (RV64.slot_four _ _ _).trans rfl) fun m0 seat text => ?_
  have seat := seat.forget (l' := (112, 8, row) :: (96, 8, word k) :: prevsFields link n table)
    fun _ => .tail _
  have t0 : readLE m0 (sp + 112) 8 = row := seat.locals.holds (112, 8, _) (by field_mem)
  have value := (seat.locals.frame.read (cell.mono fun _ h => h.2)).trans at_
  x86_block text
  simp only [zeroAdd, run.stack, t0, value]
  refine ⟨view user (o := 112) (n := 8) seat.locals.frame (by change _ ≤ 224; decide),
    user.read (cell.mono fun _ h => h.1),
    hold (x := vout) user seat code 60 4 (of_decide_eq_true rfl)
    (by decide) (fun _ => (RV64.slot_four _ _ _).trans (at_ ▸ lowHalf _)) fun m1 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨below user seat.locals.frame deep,
    by dsimp only; decide, _, .refl, FrameStage.asks (seat.forget (by simp)) deep h.short
      (enters% run) (by decide), rfl, rfl, rfl, rfl⟩

/-- The loop counter goes to the next input. -/
theorem prevsNext {vout : Word} (user : Canonical p)
    (code : Linked p I start (prevs, btcdAMD64HashPrevOuts))
    (h : OnPrevs p H sp g depth I start (Runs (prevs + 165) sp g)
      ((60, 4, vout) :: (96, 8, word k) :: prevsFields link n table) cost size msg s) :
    CheckedArrives p s fun u =>
      OnPrevs p H sp g depth I start (Runs (prevs + 192) sp g) (prevsFields link n table) cost size
        msg u ∧ u.regs 0 = word (k + 1) ∧ u.regs 2 = sp + word 120 ∧ u.regs 6 = table ∧
        u.regs 8 = n := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 96) 8 = word k := h.know (96, 8, _) (by field_mem)
  have a1 : readLE s.mem (sp + 104) 8 = n := h.know (104, 8, _) (by field_mem)
  have a2 : readLE s.mem (sp + 160) 8 = table := h.know (160, 8, _) (by field_mem)
  x86_block text 192
  simp only [zeroAdd, run.stack, a0, a1, a2]
  exact ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
      h.seat.forget (by simp), h.short⟩, (BitVec.ofNat_add k 1).symm, rfl, rfl, rfl⟩

/-- After the last input the function passes the bytes of the buffer to Sum256. -/
theorem prevsMessage {ptr room : Word} (user : Canonical p)
    (code : Linked p I start (prevs, btcdAMD64HashPrevOuts))
    (h : OnPrevs p H sp g depth I start (Runs (prevs + 192) sp g) (prevsFields link n table)
      cost size msg s) (deep : 8 ≤ depth) (r0 : s.regs 0 = n) (r8 : s.regs 8 = n)
    (buffer : FrameBuffer p H ⟨sp, depth, 224⟩ I start 120 ptr room msg s.mem) :
    CheckedArrives p s fun u =>
      InPrevs p H sp g depth I start start (Calls btcdAMD64Sha256Base (prevs + 261) sp g)
        [(176, 8, link)] cost u ∧
        FrameBuffer p H ⟨sp, depth, 224⟩ I start 120 ptr room msg u.mem ∧
        u.regs 0 = ptr ∧ u.regs 3 = word msg.length ∧ u.regs 1 = room := by
  have run := h.run
  refine from_pc run.pc ?_
  have frame := h.seat.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have base : readLE s.mem (sp + 120) 8 = _ := buffer.2.base
  have ⟨w1, w2, w3⟩ := headerWords buffer
  have len : readLE s.mem (sp + 128) 8 = _ := w1
  have roomy : readLE s.mem (sp + 136) 8 = _ := w2
  have unread : readLE s.mem (sp + 144) 8 = _ := w3
  x86_block text
  rw [ite_eq_right (by rw [r0, r8, decide_eq_true_iff]; exact lt_irrefl _)]
  x86_block text
  simp only [zeroAdd, run.stack, len, unread]
  refine ⟨h.get user (by decide), h.get user (by decide), ?_⟩
  rw [ite_eq_right (zeroFirst _)]
  x86_block text
  simp only [zeroAdd, addZero, run.stack, base, roomy]
  refine ⟨h.get user (by decide), h.get user (by decide),
    below user frame deep, by dsimp only; decide, _, .refl,
    .asked (h.seat.locals.forget (by simp)) deep (enters% run) (by decide),
    buffer.after frame (by change _ ≤ 224; decide) (pushed frame deep) (fun _ no => by cases no)
      (fun _ no => by cases no), ?_, BitVec.sub_zero _, BitVec.sub_zero _⟩
  change ptr + (0 &&& (-(room - 0)).sshiftRight 63) = ptr
  simp

/-- The function copies the hash to its frame and to the result area, and
returns. -/
theorem prevsReturn (user : Canonical p)
    (code : Linked p I start (prevs, btcdAMD64HashPrevOuts))
    (h : InPrevs p H sp g depth I start start (Runs (prevs + 261) sp g) [(176, 8, link)] cost s)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 184) g u ∧
      ShaReply.argument u.mem (sp + word 184) 32 = ShaReply.argument s.mem sp 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 224⟩ g I start start prevsArea [] cost u.mem := by
  copy_hash s sp user code h canonical link 64 184 176 224

end BtcLean.Impl.ISA.X86.SigHashes
