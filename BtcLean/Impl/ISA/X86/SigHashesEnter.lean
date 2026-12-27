import BtcLean.Impl.ISA.X86.SigHashesTurn

/-!
  # The start of newTxSigHashes and the end of its scan on x86-64

  newTxSigHashes asks for an object of 256 bytes, clears 32 bytes of its frame
  and reads the table of the inputs. After the scan it keeps the two flags in
  its frame and asks for the first hash.

  Checked claims:
  * The first block saves the arguments and calls the allocator.
  * The scan starts with both flags clear.
  * The scan ends after the last input.
  * The function returns the pointer to the result.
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

variable {p : Permissions} {H : GoHeap} {S sp g link tx ptr len cap o v0 v1 table n : Word}
  {D depth cost k : Nat} {I : Word → Prop} {start : Memory} {s : State} {known l : Fields}

/-- The type descriptor of txscript.TxSigHashes. -/
def hashesType : Word × Array (BitVec 8) :=
  (0xa31d60, #[0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0xf0, 0xd5, 0xe7, 0xce, 0x0f, 0x01, 0x01, 0x19])

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The function saves its arguments and asks for the result object. -/
theorem bodyEnter (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : GoLocals writerAssert p H ⟨S, D, 32⟩ g I start start [(0, 32)] [] 0 s.mem)
    (deep : 296 ≤ D) (call : Calls body link S g s) (r0 : s.regs 0 = tx) (r3 : s.regs 3 = ptr)
    (r1 : s.regs 1 = len) (r7 : s.regs 7 = cap) :
    CheckedArrives p s fun u =>
      ReadyIn 320 bodyArea p H (S - word 288) g (D - 288) I start start
        (Calls btcdAMD64NewObjectBase (body + 73) (S - word 288) g)
        [(288, 8, tx), (296, 8, ptr), (304, 8, len), (312, 8, cap), (280, 8, link)] 0 u ∧
        u.regs 0 = hashesType.1 := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8 + -152).toNat = S.toNat - 160 := by
    rw [show S - 8 + -152 = S - word 160 by simp only [word]; bv_decide]
    exact StackArea.below_nat (by omega)
  have bp : S - 8 - 8 = S - word 288 + word 272 := by simp only [word]; bv_decide
  have base : S - word 288 + word 272 - 272 = S - word 288 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 288, D - 288, 320⟩ g I start start bodyArea
      [(280, 8, link)] 0 s.mem := opened call h 288 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine Taproot.put user low code 272 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(280, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base, r0]
  refine Taproot.put user seat code 288 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, r1]
  refine Taproot.put user seat code 304 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd, r3]
  refine Taproot.put user seat code 296 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd, r7]
  refine Taproot.put user seat code 312 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  x86_block text
  exact ⟨below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp)) (by omega) (enters% run) (by decide),
    by change _ + _ = _; decide⟩

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The function clears the zero hash and starts the scan. -/
theorem bodyLoad (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (Runs (body + 73) sp g)
      [(288, 8, tx), (296, 8, ptr), (304, 8, len), (312, 8, cap), (280, 8, link)] [] cost s)
    (r0 : s.regs 0 = o) (row : Span (fun x => p.readable x ∧ I x) (tx + 8) 16)
    (a0 : readLE start (tx + 8) 8 = table) (a1 : readLE start (tx + 16) 8 = n) :
    CheckedArrives p s (Scanning p H sp g depth I start o link tx ptr len cap table n cost
      (body + 160) 0 0 0) := by
  have run := h.run
  refine from_pc run.pc ?_
  have seat := h.seat
  have text := code.now seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have z0 : s.regs 46 = 0 := run.low
  have z1 : s.regs 47 = 0 := run.high
  x86_block text
  simp only [zeroAdd, run.stack, r0]
  refine seatOne user seat code 264 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, addZero, run.stack]
  refine seatPair user seat code 98 (by same_at) (by same_at) (of_decide_eq_true rfl) (by decide)
    fun m0 seat text => ?_
  x86_block text
  sums run
  refine seatPair user seat code 114 (by same_at) (by same_at) (of_decide_eq_true rfl) (by decide)
    fun m0 seat text => ?_
  have g0 := row.field 0 8 (by decide)
  have g1 := row.field 8 8 (by decide)
  rw [show tx + 8 + word 0 = tx + 8 from BitVec.add_zero _] at g0
  rw [show tx + 8 + word 8 = tx + 16 by simp only [word]; bv_decide] at g1
  have t0 : readLE m0 (sp + 288) 8 = tx := seat.locals.holds (288, 8, _) (by simp)
  have t1 : readLE m0 (tx + 8) 8 = table :=
    (seat.locals.frame.read (g0.mono fun _ h => h.2)).trans a0
  x86_block text
  simp only [zeroAdd, run.stack, t0, t1]
  refine ⟨view user (o := 288) (n := 8) seat.locals.frame (by change _ ≤ 320; decide),
    user.read (g0.mono fun _ h => h.1),
    seatOne user seat code 256 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
  have t2 : readLE m0 (tx + 16) 8 = n :=
    (seat.locals.frame.read (g1.mono fun _ h => h.2)).trans a1
  x86_block text
  simp only [zeroAdd, run.stack, t2]
  refine ⟨user.read (g1.mono fun _ h => h.1),
    seatOne user seat code 208 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
  have t3 : readLE m0 (sp + 304) 8 = len := seat.locals.holds (304, 8, _) (by simp)
  have t4 : readLE m0 (sp + 296) 8 = ptr := seat.locals.holds (296, 8, _) (by simp)
  x86_block text 160
  simp only [zeroAdd, run.stack, t3, t4]
  exact ⟨view user (o := 304) (n := 8) seat.locals.frame (by change _ ≤ 320; decide),
    view user (o := 296) (n := 8) seat.locals.frame (by change _ ≤ 320; decide),
    by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
      seat.forget (by simp [z0, z1]) (by simp)⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The scan ends after the last input. -/
theorem scanEnd (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 160) k v0 v1 s)
    (all : word k = n) :
    CheckedArrives p s
      (Decided p H sp g depth I start o link tx ptr len cap table n cost v0 v1) := by
  have run := h.hold.run
  refine from_pc run.pc ?_
  have text := code.now h.hold.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_left (by rw [h.regs.index, h.regs.count, all, decide_eq_true_iff])]
  x86_block text 482
  refine ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    h.hold.seat⟩, h.regs.tx, h.old, Eq.trans ?_ h.new⟩
  change BitVec.zeroExtend 64 (BitVec.truncate 32 (s.regs 10)) &&& 0xff = s.regs 10 &&& 0xff
  bv_decide

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The function keeps the flags and asks for the hash of the outpoints. -/
theorem bodyAsk (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Decided p H sp g depth I start o link tx ptr len cap table n cost v0 v1 s)
    (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Calls btcdAMD64HashPrevOutsBase (body + 506) sp g)
        (bodyFields link tx ptr len cap o v0 v1) [] cost u ∧ u.regs 0 = tx := by
  have run := h.hold.run
  refine from_pc run.pc ?_
  have seat := h.hold.seat
  have text := code.now seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack]
  refine seatOne user seat code 131 1 (of_decide_eq_true rfl) (by decide)
    (fun _ => (read_low _ _ _).trans h.old) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine seatOne user seat code 130 1 (of_decide_eq_true rfl) (by decide)
    (fun _ => (read_low _ _ _).trans h.new) fun m0 seat text => ?_
  x86_block text
  simp only [run.stack]
  exact ⟨below user seat.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp) (by simp)) deep (enters% run) (by decide), h.tx⟩

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The function returns the pointer to its result. -/
theorem bodyReturn (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (Runs (body + 1138) sp g)
      (bodyFields link tx ptr len cap o v0 v1) known cost s) (r0 : s.regs 0 = o)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 288) g u ∧ u.regs 0 = o ∧
      ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256 [] known cost
        u.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have seat := h.seat
  have text := code.now seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 280) 8 = link := h.know (280, 8, _) (by simp)
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (by decide), h.get user (by decide),
    (congrArg BitVec.toNat back).trans_lt canonical,
    ⟨back, rfl, run.thread, run.low, run.high⟩, r0, seat.forget (by simp) fun _ mem => mem⟩

end BtcLean.Impl.ISA.X86.SigHashes
