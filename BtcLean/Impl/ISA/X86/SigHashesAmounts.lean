import BtcLean.Impl.ISA.X86.SigHashesTools

/-!
  # The blocks of btcd's hash of all spent amounts on x86-64

  calcHashInputAmounts gets the transaction and a slice with one pointer for
  each input. It allocates a buffer, calls binary.Write for the amount of each
  output, and passes the bytes to Sum256. Each block between two calls is
  symbolic.

  Checked claims:
  * Each block sets the argument registers of the call that follows it.
  * The loop passes the amounts in the order of the inputs.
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
abbrev amts : Word := btcdAMD64HashInputAmountsBase

/-- The parts of the stack that the function may change: its frame, and the
result and the spill slots above the return address. -/
abbrev amtsArea : List (Nat × Nat) := [(0, 136), (136, 64)]

/-- The words that the loop keeps: the number of inputs, the buffer, and the
table of the spent outputs with its length. -/
abbrev amtsFields (link n table len o : Word) : Fields :=
  [(96, 8, n), (112, 8, o), (176, 8, table), (184, 8, len), (128, 8, link)]

/-- The state of the function in its frame. -/
abbrev InAmts := ReadyIn 200 amtsArea

/-- The state of the function with its buffer. -/
abbrev OnAmts := StageIn 200 amtsArea

variable {p : Permissions} {H : GoHeap} {S sp g link tx o n table len row value : Word}
  {D depth cost size k : Nat} {I : Word → Prop} {start : Memory} {s : State} {msg : List UInt8}

/-- The prologue saves the arguments and clears the result area, and the
function asks for a buffer. -/
theorem amtsEnter (user : Canonical p)
    (code : Linked p I start (amts, btcdAMD64HashInputAmounts))
    (h : GoLocals writerAssert p H ⟨S, D, 64⟩ g I start start [(0, 64)] [] 0 s.mem)
    (deep : 144 ≤ D) (call : Calls amts link S g s) (r0 : s.regs 0 = tx) (r3 : s.regs 3 = table)
    (r1 : s.regs 1 = len) :
    CheckedArrives p s fun u =>
      InAmts p H (S - word 136) g (D - 136) I start start
        (Calls btcdAMD64NewObjectBase (amts + 71) (S - word 136) g)
        [(184, 8, len), (176, 8, table), (168, 8, tx), (128, 8, link)] 0 u ∧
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
  have low : GoLocals writerAssert p H ⟨S - word 136, D - 136, 200⟩ g I start start amtsArea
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
  simp only [zeroAdd, base, r0]
  refine Taproot.put user seat code 168 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, r3]
  refine Taproot.put user seat code 176 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, r1]
  refine Taproot.put user seat code 184 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd]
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

/-- The function reads the number of inputs and starts the loop. -/
theorem amtsLoad (user : Canonical p) (code : Linked p I start (amts, btcdAMD64HashInputAmounts))
    (h : OnAmts p H sp g depth I start o (Runs (amts + 71) sp g)
      [(184, 8, len), (176, 8, table), (168, 8, tx), (128, 8, link)]
      cost size msg s) (arg : s.regs 0 = o)
    (cell : Span (fun x => p.readable x ∧ I x) (tx + 16) 8)
    (count : readLE start (tx + 16) 8 = n) :
    CheckedArrives p s fun u =>
      OnAmts p H sp g depth I start o (Runs (amts + 183) sp g)
        (amtsFields link n table len o) cost size msg u ∧ u.regs 0 = o ∧
        u.regs 2 = word 0 ∧ u.regs 1 = n := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  refine keep user h.seat code 112 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have t0 : readLE m0 (sp + 168) 8 = tx := seat.locals.holds (168, 8, _) (by field_mem)
  have t1 := (seat.locals.frame.read (cell.mono fun _ h => h.2)).trans count
  x86_block text
  simp only [zeroAdd, run.stack, t0, t1]
  refine ⟨load user seat (by decide), user.read (cell.mono fun _ h => h.1),
    keep user seat code 96 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  x86_block text 183
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    seat.forget (by simp), h.short⟩, arg, rfl, rfl⟩

/-- The function writes the next amount. -/
theorem amtsTest (user : Canonical p) (code : Linked p I start (amts, btcdAMD64HashInputAmounts))
    (h : OnAmts p H sp g depth I start o (Runs (amts + 183) sp g)
      (amtsFields link n table len o) cost size msg s)
    (deep : 8 ≤ depth) (r0 : s.regs 0 = o) (r2 : s.regs 2 = word k) (r1 : s.regs 1 = n)
    (few : n.toNat < 2 ^ 63) (lt : k < n.toNat) (inside : k < len.toNat)
    (cell : Span (fun x => p.readable x ∧ I x) (table + word (8 * k)) 8)
    (at_ : readLE start (table + word (8 * k)) 8 = row)
    (entry : Span (fun x => p.readable x ∧ I x) row 8) (amount : readLE start row 8 = value) :
    CheckedArrives p s fun u =>
      OnAmts p H sp g depth I start o (Calls btcdAMD64BinaryWriteBase (amts + 165) sp g)
        ((104, 8, value) :: (88, 8, word k) :: amtsFields link n table len o) cost size msg u ∧
        u.regs 0 = btcdAMD64WriterITabBase ∧ u.regs 3 = o ∧
        u.regs 1 = btcdAMD64LittleEndianITabBase ∧ u.regs 7 = btcdAMD64ZeroBase ∧
        u.regs 6 = btcdAMD64Int64TypeBase ∧ u.regs 8 = sp + word 104 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 184) 8 = len := h.know (184, 8, _) (by field_mem)
  x86_block text
  rw [ite_eq_right (by
    rw [r1, r2, decide_eq_true_iff]
    exact not_le.mpr ((counter few lt.le).mpr lt))]
  x86_block text
  simp only [zeroAdd, run.stack, a0, r2]
  refine ⟨h.get user (by decide), ?_⟩
  rw [ite_eq_left (bounded inside)]
  x86_block text
  simp only [zeroAdd, run.stack, r2]
  refine keep user h.seat code 88 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have shift : table + (word k <<< 3) = table + word (8 * k) := by rw [eightfold]
  have t0 : readLE m0 (sp + 176) 8 = table := seat.locals.holds (176, 8, _) (by field_mem)
  have t1 := (seat.locals.frame.read (cell.mono fun _ h => h.2)).trans at_
  have t2 := (seat.locals.frame.read (entry.mono fun _ h => h.2)).trans amount
  x86_block text
  simp only [zeroAdd, addZero, run.stack, r2, t0, shift, t1, t2]
  refine ⟨load user seat (by decide), user.read (cell.mono fun _ h => h.1),
    user.read (entry.mono fun _ h => h.1),
    keep user seat code 104 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, r0]
  exact ⟨below user seat.locals.frame deep,
    by dsimp only; decide, _, .refl, asks seat deep h.short (enters% run) (by decide),
    by change _ + _ = _; decide, rfl, by change _ + _ = _; decide, by change _ + _ = _; decide,
    by change _ + _ = _; decide, rfl⟩

/-- The loop counter goes to the next amount. -/
theorem amtsNext (user : Canonical p) (code : Linked p I start (amts, btcdAMD64HashInputAmounts))
    (h : OnAmts p H sp g depth I start o (Runs (amts + 165) sp g)
      ((104, 8, value) :: (88, 8, word k) :: amtsFields link n table len o) cost size msg s) :
    CheckedArrives p s fun u =>
      OnAmts p H sp g depth I start o (Runs (amts + 183) sp g)
        (amtsFields link n table len o) cost size msg u ∧
        u.regs 0 = o ∧ u.regs 2 = word (k + 1) ∧ u.regs 1 = n := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 88) 8 = word k := h.know (88, 8, _) (by field_mem)
  have a1 : readLE s.mem (sp + 96) 8 = n := h.know (96, 8, _) (by field_mem)
  have a3 : readLE s.mem (sp + 112) 8 = o := h.know (112, 8, _) (by field_mem)
  x86_block text 183
  simp only [zeroAdd, run.stack, a0, a1, a3]
  exact ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    by dsimp only; decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, h.seat.forget (by simp), h.short⟩, rfl,
    (BitVec.ofNat_add k 1).symm, rfl⟩

/-- After the last amount the function passes the bytes of the buffer to Sum256. -/
theorem amtsMessage {ptr room : Word} (user : Canonical p)
    (code : Linked p I start (amts, btcdAMD64HashInputAmounts))
    (h : OnAmts p H sp g depth I start o (Runs (amts + 183) sp g)
      (amtsFields link n table len o) cost size msg s)
    (deep : 8 ≤ depth) (r0 : s.regs 0 = o) (r2 : s.regs 2 = n) (r1 : s.regs 1 = n)
    (buffer : GoBuffer p H ⟨sp, depth, 200⟩ I start o ptr room msg s.mem) :
    CheckedArrives p s fun u =>
      InAmts p H sp g depth I start start (Calls btcdAMD64Sha256Base (amts + 251) sp g)
        [(128, 8, link)] cost u ∧
        GoBuffer p H ⟨sp, depth, 200⟩ I start o ptr room msg u.mem ∧
        u.regs 0 = ptr ∧ u.regs 3 = word msg.length ∧ u.regs 1 = room := by
  have run := h.run
  refine from_pc run.pc ?_
  have frame := h.seat.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have base := buffer.holds.base
  have cnt := buffer.holds.size
  have roomy := buffer.holds.room
  have unread := buffer.holds.unread
  have entry (off : Nat) (fits : off + 8 ≤ 40) : UserSpan p.readable (o + word off) 8 :=
    user.read (buffer.head.read.field off 8 fits)
  x86_block text
  rw [ite_eq_left (by rw [r1, r2, decide_eq_true_iff])]
  x86_block text
  simp only [zeroAdd, r0, cnt, unread]
  refine ⟨entry 8 (by decide), entry 24 (by decide), ?_⟩
  rw [ite_eq_right (zeroFirst _)]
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
theorem amtsReturn (user : Canonical p)
    (code : Linked p I start (amts, btcdAMD64HashInputAmounts))
    (h : InAmts p H sp g depth I start start (Runs (amts + 251) sp g) [(128, 8, link)] cost s)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧
      ShaReply.argument u.mem (sp + word 136) 32 = ShaReply.argument s.mem sp 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 200⟩ g I start start amtsArea [] cost u.mem := by
  copy_hash s sp user code h canonical link 56 136 128 200

end BtcLean.Impl.ISA.X86.SigHashes
