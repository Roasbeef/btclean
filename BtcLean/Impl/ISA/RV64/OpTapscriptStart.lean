import BtcLean.Impl.ISA.RV64.JoinWindow
import BtcLean.Impl.ISA.RV64.OpTapscriptFrame
import BtcLean.Impl.ISA.RV64.TapscriptClear
import BtcLean.Impl.ISA.TapscriptEngine
import BtcLean.Impl.ISA.TapscriptGiven

/-!
  # btcd's CHECKSIG opcode selects tapscript on RV64

  After both pops the opcode reads the witness program and the context of the
  script path from the engine. In tapscript the engine has a witness program of
  a version other than zero, and a context. The opcode then clears the record of
  the active verifier. The checks of an empty legacy signature do not apply.

  Checked claims:
  * The opcode keeps the key, the signature and the engine.
  * A signature that is not empty leads to the count of signature operations, and
    an empty signature leads to the rules for the key.
-/

namespace BtcLean.Impl.ISA.RV64.OpTapscript

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link x : Word} {depth cost n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {q : Operands} {l : Fields}
  {sig key : List UInt8} {R : Nat → State → Prop}

/-- A loop of four rounds. -/
theorem fourRounds (step : ∀ t n, n < 4 → R n t → CheckedArrives p t (R (n + 1))) (h : R 0 s) :
    Served p lib (R 4) s :=
  .block (step s 0 (by decide) h) fun t h => .block (step t 1 (by decide) h) fun t h =>
    .block (step t 2 (by decide) h) fun t h => .block (step t 3 (by decide) h) fun _ h => .done h

/-- In tapscript the opcode starts the loop that clears the record. -/
theorem select (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (checkSig + 108) (held q link sig key) cost s)
    (loaded : Loaded q sig s.regs) (engine : Tapscript (fun x => p.readable x ∧ I x) start q.vm x)
    (line : q.vm.toNat % 8 = 0) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first (checkSig + 330) (held q link sig key) cost u ∧
        Loaded q sig u.regs ∧ u.regs 5 = sp + word 432 ∧ u.regs 6 = sp + word 688 := by
  obtain ⟨a0, a1, a2, a6⟩ := loaded
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have place (off : Nat) (even : off % 8 = 0) : (q.vm + word off).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have wide := engine.program.field 8 8 (by decide)
  rw [BitVec.add_assoc, show (384 : Word) + word 8 = 392 by decide] at wide
  have w1 : readLE s.mem (q.vm + 392) 8 = _ := h.locals.frame.read (wide.mono fun _ h => h.2)
  have w2 : readLE s.mem (q.vm + 424) 8 = x :=
    (h.locals.frame.read (engine.place.mono fun _ h => h.2)).trans engine.context
  rv_window text ex
  simp only [a6, w1]
  refine ⟨⟨place 392 rfl, wide.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_left (by simpa using engine.witness)]
  rv_window text ex
  simp only [a6, w2]
  refine ⟨⟨place 424 rfl, engine.place.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_left (by simpa using engine.some)]
  rv_until text ex 330
  simp only [h.stack]
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, h.locals⟩, ⟨a0, a1, a2, a6⟩, rfl, by
    simp [Btcd.RiscV.put, word]⟩

/-- The state of the loop after `n` rounds. -/
def Clearing (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : Operands) (link : Word) (sig key : List UInt8) (cost n : Nat)
    (s : State) : Prop :=
  InOp p H sp g depth I start first (if n = 4 then checkSig + 370 else checkSig + 330)
    (held q link sig key) cost s ∧ Loaded q sig s.regs ∧
    s.regs 5 = sp + word (432 + 64 * n) ∧ s.regs 6 = sp + word 688

/-- One round of the loop clears 64 bytes, moves the address and compares it. -/
local macro "clear_round " h:ident code:ident o0:num o1:num o2:num o3:num o4:num o5:num o6:num
    o7:num : tactic =>
  `(tactic|
    (obtain ⟨ready, ⟨a0, a1, a2, a6⟩, at_, last⟩ := $h
     refine from_pc (ready.pc.trans (ite_eq_right (by decide))) ?_
     have text := ($code).now ready.locals.frame
     have ex := ($code).1
     have seat := ready.locals
     dsimp only at text ex
     clear_step seat text ex $code at_ $o0
     clear_step seat text ex $code at_ $o1
     clear_step seat text ex $code at_ $o2
     clear_step seat text ex $code at_ $o3
     clear_step seat text ex $code at_ $o4
     clear_step seat text ex $code at_ $o5
     clear_step seat text ex $code at_ $o6
     clear_step seat text ex $code at_ $o7
     rv_window text ex
     simp only [at_, last]
     refine ⟨_, .refl, ⟨?_, ready.stack, ready.thread, seat⟩, ⟨a0, a1, a2, a6⟩, by
       simp [Btcd.RiscV.put, word, BitVec.add_assoc], last⟩))

/-- One round of the loop. -/
theorem clear (code : Linked p I start opText) (small : n < 4)
    (h : Clearing p H sp g depth I start first q link sig key cost n s) :
    CheckedArrives p s (Clearing p H sp g depth I start first q link sig key cost (n + 1)) := by
  interval_cases n
  · clear_round h code 432 440 448 456 464 472 480 488
    dsimp only
    rw [ite_eq_left (by simp only [word]; bv_decide)]
    decide
  · clear_round h code 496 504 512 520 528 536 544 552
    dsimp only
    rw [ite_eq_left (by simp only [word]; bv_decide)]
    decide
  · clear_round h code 560 568 576 584 592 600 608 616
    dsimp only
    rw [ite_eq_left (by simp only [word]; bv_decide)]
    decide
  clear_round h code 624 632 640 648 656 664 672 680
  dsimp only
  rw [ite_eq_right (by simp only [word]; bv_decide)]
  decide

/-- The opcode reaches the tapscript case. -/
theorem route (code : Linked p I start opText)
    (h : Clearing p H sp g depth I start first q link sig key cost 4 s)
    (engine : Tapscript (fun x => p.readable x ∧ I x) start q.vm x)
    (line : q.vm.toNat % 8 = 0) (short : sig.length < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InOp p H sp g depth I start first (if sig = [] then checkSig + 512 else checkSig + 414)
        (held q link sig key) cost u ∧ Loaded q sig u.regs ∧ u.regs 5 = x := by
  obtain ⟨ready, ⟨a0, a1, a2, a6⟩, at_, last⟩ := h
  refine from_pc (ready.pc.trans (ite_eq_left rfl)) ?_
  have text := code.now ready.locals.frame
  have ex := code.1
  have seat := ready.locals
  dsimp only at text ex
  have place (off : Nat) (even : off % 8 = 0) : (q.vm + word off).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have wide := engine.program.field 8 8 (by decide)
  rw [BitVec.add_assoc, show (384 : Word) + word 8 = 392 by decide] at wide
  have low := engine.program.field 0 8 (by decide)
  rw [show q.vm + 384 + word 0 = q.vm + 384 from BitVec.add_zero _] at low
  clear_step seat text ex code at_ 688
  clear_step seat text ex code at_ 696
  clear_step seat text ex code at_ 704
  clear_step seat text ex code at_ 712
  rename_i m0 _
  have w0 : readLE m0 (q.vm + 384) 8 = _ := seat.frame.read (low.mono fun _ h => h.2)
  have w1 : readLE m0 (q.vm + 392) 8 = _ := seat.frame.read (wide.mono fun _ h => h.2)
  have w2 : readLE m0 (q.vm + 424) 8 = x :=
    (seat.frame.read (engine.place.mono fun _ h => h.2)).trans engine.context
  rv_window text ex
  simp only [a6, w1]
  refine ⟨⟨place 392 rfl, wide.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_right (by simpa using engine.witness)]
  rv_window text ex
  simp only [a6, w0]
  refine ⟨⟨place 384 rfl, low.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_right (by simpa using engine.version)]
  rv_window text ex
  simp only [a6, w2]
  refine ⟨⟨place 424 rfl, engine.place.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_right (by simpa using engine.some)]
  have none : (word sig.length = 0) = (sig = []) := by
    rw [← List.length_eq_zero_iff]
    refine propext ⟨fun nil => ?_, fun nil => by rw [nil]; rfl⟩
    have := congrArg BitVec.toNat nil
    rwa [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short] at this
  rv_window text ex
  simp only [a1, beq_iff_eq, none]
  by_cases nil : sig = []
  · rw [ite_eq_left nil, ite_eq_left nil]
    exact ⟨_, .refl, ⟨by dsimp only; decide, ready.stack, ready.thread, seat⟩, ⟨a0, a1, a2, a6⟩,
      rfl⟩
  rw [ite_eq_right nil, ite_eq_right nil]
  exact ⟨_, .refl, ⟨by dsimp only; decide, ready.stack, ready.thread, seat⟩, ⟨a0, a1, a2, a6⟩,
    rfl⟩

end BtcLean.Impl.ISA.RV64.OpTapscript
