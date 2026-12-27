import BtcLean.Impl.ISA.RV64.ByteWipe
import BtcLean.Impl.ISA.RV64.SigHashesTurn

/-!
  # The start of newTxSigHashes and the end of its scan on RV64

  newTxSigHashes asks for an object of 256 bytes, clears 32 bytes of its frame
  and reads the table of the inputs. After the scan it keeps the two flags in
  its frame and asks for the first hash.

  Checked claims:
  * The first block saves the arguments and calls the allocator.
  * The scan starts with both flags clear.
  * The scan ends after the last input.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.ByteLoop (store4 zerosHigh zeroHigh)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {S sp g link tx ptr len cap o v0 v1 table n : Word}
  {D depth cost k : Nat} {I : Word → Prop} {start : Memory} {s : State} {known l : Fields}

/-- The type descriptor of txscript.TxSigHashes. -/
def hashesType : Word × Array (BitVec 8) :=
  (0x50a680, #[0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0xf0, 0xd5, 0xe7, 0xce, 0x0f, 0x01, 0x01, 0x19])

/-- The words that the function keeps from its caller. -/
abbrev givenFields (link tx ptr len cap : Word) : Fields :=
  [(288, 8, tx), (296, 8, ptr), (304, 8, len), (312, 8, cap), (0, 8, link)]

/-- The function saves its arguments and asks for the result object. -/
theorem bodyEnter (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : GoLocals writerAssert p H ⟨S, D, 40⟩ g I start start [(8, 32)] [] 0 s.mem)
    (deep : 280 ≤ D) (pc : s.pc = body) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (r10 : s.regs 10 = tx) (r11 : s.regs 11 = ptr) (r12 : s.regs 12 = len)
    (r13 : s.regs 13 = cap) :
    CheckedArrives p s fun u =>
      ReadyIn 320 bodyArea p H (S - word 280) g (D - 280) I start start
        btcdRV64NewObjectTrampolineBase (givenFields link tx ptr len cap) 0 u ∧
        u.regs 1 = body + 66 ∧ u.regs 10 = hashesType.1 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 280, D - 280, 320⟩ g I start start bodyArea []
      0 s.mem := h.deeper (k := 280) deep rfl
  have base : S + -280 = S - word 280 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  have below : (S + -152).toNat = S.toNat - 152 := by
    rw [show S + -152 = S - word 152 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  rw [ite_eq_left (by rw [decide_eq_true_iff, below]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  simp only [r10]
  refine put seat code 288 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [r13]
  refine put seat code 312 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [r12]
  refine put seat code 304 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  simp only [r11]
  refine put seat code 296 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat.forget (by simp)⟩,
    by change _ + _ = _; decide, by change _ + _ = _; decide⟩

/-- The function clears the zero hash and starts the scan. -/
theorem bodyLoad (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (body + 66) (givenFields link tx ptr len cap) [] cost s)
    (r10 : s.regs 10 = o) (even : tx.toNat % 8 = 0)
    (row : Span (fun x => p.readable x ∧ I x) (tx + 8) 16)
    (a0 : readLE start (tx + 8) 8 = table) (a1 : readLE start (tx + 16) 8 = n) :
    CheckedArrives p s
      (Turning p H sp g depth I start o link tx ptr len cap table n cost 0 0 0) := by
  refine from_pc h.pc ?_
  have seat := h.seat
  have text := code.now seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack, r10]
  refine seatOne seat code 272 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_until text ex 76
  have wipe : Linked p I start (body + 76, zerosHigh) := Linked.slice code 76 (by decide +kernel)
  have frame := seat.locals.frame
  refine CheckedArrives.next (zeroHigh wipe.1 (wipe.now frame) (by
    change s.regs 2 + 138 = s.regs 2 + 106 + 32
    rw [BitVec.add_assoc]
    rfl) (by
    change Span _ (s.regs 2 + 106) _
    rw [h.stack]
    exact frame.held.high (off := 106) frame.held.write (by dsimp only; decide)))
    fun u ⟨pc, keep, mem⟩ => ?_
  replace mem : u.mem = store4 m0 (sp + word 106) fun _ => 0 := mem.trans (by
    change store4 m0 (s.regs 2 + 106) _ = _
    rw [h.stack]
    rfl)
  have u2 : u.regs 2 = sp := (keep 2 (by decide)).trans h.stack
  have u27 : u.regs 27 = g := (keep 27 (by decide)).trans h.thread
  have u10 : u.regs 10 = o := (keep 10 (by decide)).trans r10
  have seat := seat.save4 (v := fun _ => 0) 106 (of_decide_eq_true rfl) (by decide)
    (by dsimp only; decide)
  rw [← mem] at seat
  refine from_pc (pc.trans (by decide : body + 76 + 38 = body + 114)) ?_
  have text := code.now seat.locals.frame
  have g0 := row.field 0 8 (by decide)
  have g1 := row.field 8 8 (by decide)
  rw [show tx + 8 + word 0 = tx + 8 from BitVec.add_zero _] at g0
  rw [show tx + 8 + word 8 = tx + 16 by simp only [word]; bv_decide] at g1
  have t0 : readLE u.mem (sp + 288) 8 = tx := seat.locals.holds (288, 8, _) (by simp)
  have t1 : readLE u.mem (tx + 8) 8 = table :=
    (seat.locals.frame.read (g0.mono fun _ h => h.2)).trans a0
  have t2 : readLE u.mem (tx + 16) 8 = n :=
    (seat.locals.frame.read (g1.mono fun _ h => h.2)).trans a1
  rv_window text ex
  simp only [u2, t0, t1, t2]
  refine ⟨seat.locals.frame.get (by dsimp only; decide),
    ⟨lined_word (k := 8) even rfl, g0.mono fun _ h => h.1⟩,
    ⟨lined_word (k := 16) even rfl, g1.mono fun _ h => h.1⟩,
    seatOne seat code 216 8 (of_decide_eq_true rfl) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  have t3 : readLE m1 (sp + 304) 8 = len := seat.locals.holds (304, 8, _) (by simp)
  have t4 : readLE m1 (sp + 296) 8 = ptr := seat.locals.holds (296, 8, _) (by simp)
  rv_until text ex 148
  simp only [u2, t3, t4]
  refine ⟨seat.locals.frame.get (by dsimp only; decide),
    seat.locals.frame.get (by dsimp only; decide), _, .refl,
    ⟨⟨by dsimp only; decide, u2, u27, seat.forget (fun f mem => ?_) fun _ h => h⟩,
      ⟨(BitVec.add_zero _).symm, rfl, rfl, rfl, u10, rfl, rfl, rfl⟩⟩, rfl⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

/-- The scan ends after the last input. -/
theorem scanEnd (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Turning p H sp g depth I start o link tx ptr len cap table n cost k v0 v1 s)
    (all : word k = n) :
    CheckedArrives p s (Decided p H sp g depth I start o link tx ptr len cap n cost v0 v1) := by
  obtain ⟨⟨h, regs⟩, r5⟩ := h
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_left (by rw [regs.index, regs.count, all, decide_eq_true_iff])]
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, r5, regs.old, regs.new⟩

/-- The function keeps the flags and asks for the hash of the outpoints. -/
theorem bodyAsk (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Decided p H sp g depth I start o link tx ptr len cap n cost v0 v1 s) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o btcdRV64HashPrevOutsBase
        (bodyFields link tx ptr len cap o v0 v1) [] cost u ∧ u.regs 1 = body + 444 ∧
        u.regs 10 = tx := by
  obtain ⟨h, r5, r13, r12⟩ := h
  refine from_pc h.pc ?_
  have seat := h.seat
  have text := code.now seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack]
  refine seatOne seat code 139 1 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => (read_low _ _ _).trans r13) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine seatOne seat code 138 1 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => (read_low _ _ _).trans r12) fun m0 seat text => ?_
  rv_window text ex
  refine ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread,
    seat.forget (fun f mem => ?_) fun _ h => h⟩, by change _ + _ = _; decide, r5⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

end BtcLean.Impl.ISA.RV64.SigHashes
