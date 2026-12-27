import BtcLean.Impl.ISA.X86.SigHashesTools

/-!
  # The blocks of btcd's hash of all outputs on x86-64

  calcHashOutputs allocates a buffer, calls WriteTxOut for each output of the
  transaction, and passes the bytes to Sum256. Each block between two calls is
  symbolic.

  Checked claims:
  * Each block sets the argument registers of the call that follows it.
  * The loop passes the outputs in the order of the transaction.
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
abbrev outs : Word := btcdAMD64HashOutputsBase

/-- The parts of the stack that the function may change: its frame, and the
result and the spill slot above the return address. -/
abbrev outsArea : List (Nat × Nat) := [(0, 136), (136, 40)]

/-- The words that the loop keeps: the number of outputs, their table and the
buffer. -/
abbrev outsFields (link n table o : Word) : Fields :=
  [(96, 8, n), (104, 8, table), (112, 8, o), (128, 8, link)]

/-- The state of the function in its frame. -/
abbrev InOuts := ReadyIn 176 outsArea

/-- The state of the function with its buffer. -/
abbrev OnOuts := StageIn 176 outsArea

variable {p : Permissions} {H : GoHeap} {S sp g link tx o n table : Word}
  {D depth cost size k : Nat} {I : Word → Prop} {start : Memory} {s : State} {msg : List UInt8}

/-- The prologue clears the result area, and the function asks for a buffer. -/
theorem outsEnter (user : Canonical p) (code : Linked p I start (outs, btcdAMD64HashOutputs))
    (h : GoLocals writerAssert p H ⟨S, D, 40⟩ g I start start [(0, 40)] [] 0 s.mem)
    (deep : 144 ≤ D) (call : Calls outs link S g s) (arg : s.regs 0 = tx) :
    CheckedArrives p s fun u =>
      InOuts p H (S - word 136) g (D - 136) I start start
        (Calls btcdAMD64NewObjectBase (outs + 55) (S - word 136) g)
        [(168, 8, tx), (128, 8, link)] 0 u ∧
        u.regs 0 = GoType.buffer.base := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8).toNat = S.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
  have bp : S - 8 - 8 = S - word 136 + word 120 := by simp only [word]; bv_decide
  have base : S - word 136 + word 120 - 120 = S - word 136 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 136, D - 136, 176⟩ g I start start outsArea
      [(128, 8, link)] 0 s.mem := opened call h 136 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine Taproot.put user low code 120 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(128, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base, arg]
  refine Taproot.put user seat code 168 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, addZero]
  refine putPair user seat code 136 ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩ (by decide)
    fun m6 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 152 ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩ (by decide)
    fun m7 seat text => ?_
  x86_block text
  exact ⟨below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    .asked seat (by omega) (enters% run) (by decide),
    by change _ + _ = _; decide⟩

/-- The function reads the table of the outputs and starts the loop. -/
theorem outsLoad (user : Canonical p) (code : Linked p I start (outs, btcdAMD64HashOutputs))
    (h : OnOuts p H sp g depth I start o (Runs (outs + 55) sp g) [(168, 8, tx), (128, 8, link)]
      cost size msg s) (arg : s.regs 0 = o)
    (row : Span (fun x => p.readable x ∧ I x) (tx + 32) 16)
    (r0 : readLE start (tx + 32) 8 = table) (r1 : readLE start (tx + 40) 8 = n) :
    CheckedArrives p s fun u =>
      OnOuts p H sp g depth I start o (Runs (outs + 141) sp g)
        (outsFields link n table o) cost size msg u ∧ u.regs 0 = o ∧
        u.regs 3 = word 0 ∧ u.regs 1 = n ∧ u.regs 2 = table := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have g0 := row.field 0 8 (by decide)
  have g1 := row.field 8 8 (by decide)
  rw [show tx + 32 + word 0 = tx + 32 from BitVec.add_zero _] at g0
  rw [show tx + 32 + word 8 = tx + 40 by simp only [word]; bv_decide] at g1
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  refine keep user h.seat code 112 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have t0 : readLE m0 (sp + 168) 8 = tx := seat.locals.holds (168, 8, _) (by field_mem)
  have t1 := (seat.locals.frame.read (g0.mono fun _ h => h.2)).trans r0
  x86_block text
  simp only [zeroAdd, run.stack, t0, t1]
  refine ⟨load user seat (by decide), user.read (g0.mono fun _ h => h.1),
    keep user seat code 104 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  have t1 := (seat.locals.frame.read (g1.mono fun _ h => h.2)).trans r1
  x86_block text
  simp only [zeroAdd, run.stack, t1]
  refine ⟨user.read (g1.mono fun _ h => h.1),
    keep user seat code 96 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
  x86_block text 141
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    seat.forget (by simp), h.short⟩, arg, rfl, rfl, rfl⟩

/-- The function writes the next output. -/
theorem outsTest (user : Canonical p) (code : Linked p I start (outs, btcdAMD64HashOutputs))
    (h : OnOuts p H sp g depth I start o (Runs (outs + 141) sp g)
      (outsFields link n table o) cost size msg s)
    (deep : 8 ≤ depth) (r0 : s.regs 0 = o) (r3 : s.regs 3 = word k) (r1 : s.regs 1 = n)
    (r2 : s.regs 2 = table) (few : n.toNat < 2 ^ 63) (lt : k < n.toNat)
    (row : Span (fun x => p.readable x ∧ I x) (table + word (8 * k)) 8) :
    CheckedArrives p s fun u =>
      OnOuts p H sp g depth I start o (Calls btcdAMD64WriteTxOutBase (outs + 118) sp g)
        ((88, 8, word k) :: outsFields link n table o) cost size msg u ∧
        u.regs 0 = btcdAMD64WriterITabBase ∧ u.regs 3 = o ∧
        u.regs 1 = 0 ∧ u.regs 7 = 0 ∧ u.regs 6 = readLE start (table + word (8 * k)) 8 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_left (by rw [r3, r1, decide_eq_true_iff, counter few lt.le]; exact lt)]
  x86_block text
  simp only [zeroAdd, run.stack, r3]
  refine keep user h.seat code 88 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have at_ : table + (word k <<< 3) = table + word (8 * k) := by rw [eightfold]
  have cell := seat.locals.frame.read (row.mono fun _ h => h.2)
  x86_block text
  simp only [zeroAdd, addZero, run.stack, r3, r2, r0, at_, cell]
  exact ⟨user.read (row.mono fun _ h => h.1), below user seat.locals.frame deep,
    by dsimp only; decide, _, .refl, asks seat deep h.short (enters% run) (by decide),
    by change _ + _ = _; decide, rfl, rfl, rfl, rfl⟩

/-- The loop counter goes to the next output. -/
theorem outsNext (user : Canonical p) (code : Linked p I start (outs, btcdAMD64HashOutputs))
    (h : OnOuts p H sp g depth I start o (Runs (outs + 118) sp g)
      ((88, 8, word k) :: outsFields link n table o) cost size msg s) :
    CheckedArrives p s fun u =>
      OnOuts p H sp g depth I start o (Runs (outs + 141) sp g)
        (outsFields link n table o) cost size msg u ∧
        u.regs 0 = o ∧ u.regs 3 = word (k + 1) ∧ u.regs 1 = n ∧ u.regs 2 = table := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 88) 8 = word k := h.know (88, 8, _) (by field_mem)
  have a1 : readLE s.mem (sp + 96) 8 = n := h.know (96, 8, _) (by field_mem)
  have a2 : readLE s.mem (sp + 104) 8 = table := h.know (104, 8, _) (by field_mem)
  have a3 : readLE s.mem (sp + 112) 8 = o := h.know (112, 8, _) (by field_mem)
  x86_block text 141
  simp only [zeroAdd, run.stack, a0, a1, a2, a3]
  exact ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    h.get user (by decide), by dsimp only; decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, h.seat.forget (by simp), h.short⟩, rfl,
    (BitVec.ofNat_add k 1).symm, rfl, rfl⟩

/-- After the last output the function passes the bytes of the buffer to Sum256. -/
theorem outsMessage {ptr room : Word} (user : Canonical p)
    (code : Linked p I start (outs, btcdAMD64HashOutputs))
    (h : OnOuts p H sp g depth I start o (Runs (outs + 141) sp g)
      (outsFields link n table o) cost size msg s)
    (deep : 8 ≤ depth) (r0 : s.regs 0 = o) (r3 : s.regs 3 = n) (r1 : s.regs 1 = n)
    (buffer : GoBuffer p H ⟨sp, depth, 176⟩ I start o ptr room msg s.mem) :
    CheckedArrives p s fun u =>
      InOuts p H sp g depth I start start (Calls btcdAMD64Sha256Base (outs + 197) sp g)
        [(128, 8, link)] cost u ∧
        GoBuffer p H ⟨sp, depth, 176⟩ I start o ptr room msg u.mem ∧
        u.regs 0 = ptr ∧ u.regs 3 = word msg.length ∧ u.regs 1 = room := by
  have run := h.run
  refine from_pc run.pc ?_
  have frame := h.seat.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have base := buffer.holds.base
  have len := buffer.holds.size
  have roomy := buffer.holds.room
  have unread := buffer.holds.unread
  have entry (off : Nat) (fits : off + 8 ≤ 40) : UserSpan p.readable (o + word off) 8 :=
    user.read (buffer.head.read.field off 8 fits)
  x86_block text
  rw [ite_eq_right (by rw [r3, r1, decide_eq_true_iff]; exact lt_irrefl _)]
  x86_block text
  simp only [zeroAdd, r0, len, unread]
  refine ⟨entry 8 (by decide), entry 24 (by decide), ?_⟩
  rw [ite_eq_right (by simp)]
  x86_block text
  simp only [zeroAdd, addZero, run.stack, base, roomy, r0]
  refine ⟨by simpa [word] using entry 0 (by decide), entry 16 (by decide),
    below user frame deep, by dsimp only; decide, _, .refl,
    .asked (h.seat.locals.forget (by simp)) deep (enters% run) (by decide),
    buffer.after (pushed frame deep) (fun _ no => by cases no) (fun _ no => by cases no), ?_,
    BitVec.sub_zero _, BitVec.sub_zero _⟩
  change ptr + (0 &&& (-(room - 0)).sshiftRight 63) = ptr
  simp

/-- The function copies the hash to its frame and to the result area, and
returns. -/
theorem outsReturn (user : Canonical p) (code : Linked p I start (outs, btcdAMD64HashOutputs))
    (h : InOuts p H sp g depth I start start (Runs (outs + 197) sp g) [(128, 8, link)] cost s)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧
      ShaReply.argument u.mem (sp + word 136) 32 = ShaReply.argument s.mem sp 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 176⟩ g I start start outsArea [] cost u.mem := by
  copy_hash s sp user code h canonical link 56 136 128 176

end BtcLean.Impl.ISA.X86.SigHashes
