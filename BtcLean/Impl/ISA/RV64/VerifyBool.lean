import BtcLean.Impl.ISA.LoopTable
import BtcLean.Impl.ISA.LoopWrap
import BtcLean.Impl.ISA.RV64.LoopFail
import BtcLean.Impl.ISA.RV64.VerifyBoolCode

/-!
  # btcd's abstractVerify on RV64

  OP_VERIFY and the VERIFY forms of the comparison and signature opcodes end
  with abstractVerify. It removes the top item from the main stack. If the item
  is not true, it returns an error with the code of the caller. The opcode
  record and the error code are arbitrary here.

  Checked claims:
  * With a true item on top, abstractVerify returns nil and leaves the other
    items.
  * With a false item or an empty stack it returns an error.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (OpTable)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Loop (ErrorCode record_lined)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (InData record rvData word)
open BtcLean.Script (castToBool)

set_option maxRecDepth 32768

/-- What abstractVerify needs besides the stack. -/
structure VerifyBoolCode (G : Ground) (lib : Library) : Prop where
  /-- abstractVerify. -/
  text : Linked G.p G.I G.start (btcdRV64AbstractVerifyBase, btcdRV64AbstractVerify)
  /-- PopBool and nipN. -/
  bool : BoolCode G lib
  /-- The opcode table. -/
  table : OpTable G.p G.I btcdRV64OpcodesBase G.start
  /-- The message and the conversion of an error. -/
  error : ErrorCode G lib

variable {G : Ground} {lib : Library} {out : State → Prop} {s : State} {items : List Item}
  {d cost : Nat} {op : UInt8}

open VerifyBool

/-- abstractVerify takes a Boolean value off the main stack and fails if it is
not true. -/
theorem verifyBool (code : VerifyBoolCode G lib) (c : Calls G d btcdRV64AbstractVerifyBase s)
    (deep : 232 ≤ d) (st : Items G items s.mem) (few : items.length ≤ G.rows)
    (name : s.regs 10 = record btcdRV64OpcodesBase op) (self : s.regs 11 = G.vm)
    (price : ∀ n ≤ 29, G.H.charge 24 + G.H.charge n + G.H.charge 24 ≤ cost)
    (room : cost ≤ G.H.room s.mem)
    (k : ∀ t, Back s t →
      GoSpent G.H (s.regs 2) [(s.regs 2 + word 8, 40), (G.vm + 296, 8)] cost s.mem t.mem →
      Verified G items (t.regs 10) t.mem → Served G.p lib out t) :
    Served G.p lib out s := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨pc, even, thread, e⟩ := c
  dsimp only at pc even thread e st name self room k
  subst pc
  obtain ⟨f, eq⟩ : ∃ f, r 2 = f + word 72 := ⟨r 2 - word 72, (BitVec.sub_add_cancel _ _).symm⟩
  rw [eq] at e
  replace k : ∀ (t : State) (l : List (Nat × Word)) (more : Nat) (heap : Memory),
      t.pc = r 1 &&& ~~~1 → t.regs 2 = f + word 72 → t.regs 27 = G.g → t.mem = heap →
      Body G f 160 72 40 [(G.vm + 296, 8)] m more l heap → more ≤ cost →
      Verified G items (t.regs 10) heap → Served G.p lib out t := by
    rintro t l more _ pc sp g rfl b le value
    have spent := b.spent
    rw [show f + word (72 + 8) = f + word 72 + word 8 by
      rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]] at spent
    exact k t ⟨pc.trans even, sp.trans eq.symm, g.trans thread.symm⟩
      (by rw [eq]; exact spent.wider (fun _ h => h) le) value
  obtain ⟨read, write, align⟩ := e.under (by omega) rfl
  obtain ⟨guard, bound⟩ := e.guard (by dsimp only; omega)
  refine .block (opened (code.text.now e.frame) code.text.1 eq (by rw [thread]; exact guard)
    (by rw [thread]; exact bound) write align (by
      rw [self]
      simpa using e.read.2 0 (by decide)))
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, self1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 self1 mem1
  subst pc1
  let first : Segwit.Fields := [(0, 8, r 1), (0, 8, r 1), (80, 8, r 10), (96, 8, r 12)]
  have b0 : Body G f 160 72 40 [(G.vm + 296, 8)] m 0 [(0, r 1), (80, r 10)] m1 := by
    rw [mem1]
    exact Body.enter (st := first) e le_rfl (by omega) rfl (by simp [home]) rfl rfl
  have st0 : Items G items m1 := by
    rw [mem1]
    exact Body.enter_items (args := 40) (st := first) e le_rfl (by omega) rfl rfl st
  have load : DataAccess G.p.readable f 8 := by
    simpa [word] using b0.stage.frame.load (off := 0) (by dsimp only; omega) rfl
  have g1' := g1.trans thread
  have calls : Calls G 160 btcdRV64PopBoolBase ⟨btcdRV64PopBoolBase, r1, m1⟩ :=
    ⟨rfl, by dsimp only; rw [link1]; decide, g1', by
      dsimp only
      rw [sp1]
      exact b0.stage.enter le_rfl (by dsimp only; omega)⟩
  have pay := b0.spent.grown.room
  have some := price 0 (by decide)
  refine popBool code.bool calls le_rfl st0 few (self1.trans (by rw [self]))
    (by dsimp only; omega) fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2⟩ spent tested => ?_
  dsimp only at pc2 sp2 g2 spent tested
  rw [link1] at pc2
  subst pc2
  rw [sp1] at spent sp2
  have g2' := g2.trans g1'
  have b1 := b0.step (o := 8) (n := 16) (spent.wider (by simp) le_rfl) rfl (by decide) (by decide)
  have fr1 := b1.stage.frame
  have back := b1.words.get (off := 0) rfl
  rw [show f + word 0 = f from BitVec.add_zero _] at back
  cases items with
  | nil =>
    refine .block (refused (code.text.now fr1) code.text.1 sp2 back load tested)
      fun t ⟨pc, sp, g, err, mem⟩ =>
        k t _ _ _ pc sp (g.trans g2') mem b1 (by omega) (by rw [err]; exact tested)
  | cons x rest =>
    obtain ⟨value, fine, st1⟩ := tested
    by_cases yes : castToBool x.bytes
    · refine .block (passed (code.text.now fr1) code.text.1 sp2 back load fine
        (by rw [value, ite_eq_left yes])) fun t ⟨pc, sp, g, err, mem⟩ =>
          k t _ _ _ pc sp (g.trans g2') mem b1 (by omega) ?_
      simp only [Verified, yes, ↓reduceIte]
      exact ⟨err, st1⟩
    have saved := b1.words.get (off := 80) rfl
    rw [name] at saved
    have slot (o : Word) (fits : o.toNat + 8 ≤ 32) (even : o.toNat % 8 = 0) :
        DataAccess G.p.readable (record btcdRV64OpcodesBase op + o) 8 :=
      Spend.rvSlot (code.table.read op) (record_lined code.table.lined) fits (by decide) even
    obtain ⟨known, _, short⟩ := code.error.names op
    have field (o : Nat) (fits : o + 8 ≤ 32) :
        readLE m2 (record btcdRV64OpcodesBase op + word o) 8 =
          readLE G.start (record btcdRV64OpcodesBase op + word o) 8 :=
      fr1.read ((code.table.fixed op).field o 8 fits)
    refine .block (asks (code.text.now fr1) code.text.1 sp2 fine
      (by rw [value, ite_eq_right yes]) saved (fr1.load (off := 80) (by dsimp only; omega) rfl)
      (slot 8 (by decide) (by decide)) (slot 16 (by decide) (by decide)))
      fun ⟨_, r3, m3⟩ ⟨pc3, link3, sp3, g3, buffer3, ptr3, len3, text3, seven3, mem3⟩ => ?_
    dsimp only at pc3 link3 sp3 g3 buffer3 ptr3 len3 text3 seven3 mem3
    subst pc3 mem3
    have ptr : r3 11 = readLE G.start (record btcdRV64OpcodesBase op + 8) 8 :=
      ptr3.trans (field 8 (by decide))
    have len : r3 12 = readLE G.start (record btcdRV64OpcodesBase op + 16) 8 :=
      len3.trans (field 16 (by decide))
    have total : (r3 12).toNat + (r3 14).toNat ≤ 29 := by
      rw [len, seven3]
      change (readLE G.start (record btcdRV64OpcodesBase op + 16) 8).toNat ≤ 22 at short
      change _ + 7 ≤ 29
      omega
    have fee := price _ total
    refine b1.two code.error link3 (by decide) sp3 buffer3 (by rw [ptr, len]; exact known)
      (by rw [text3, seven3]; unfold InData; decide +kernel) rfl (by decide) (by decide)
      (by omega) fun ⟨_, r4, m4⟩ pc4 sp4 g4 b2 => ?_
    dsimp only at pc4 sp4 g4 b2
    subst pc4
    refine .block (fills (code.text.now b2.stage.frame) code.text.1 sp4 write align read)
      fun ⟨_, r5, m5⟩ ⟨pc5, link5, sp5, g5, type5, value5, a, b, c, mem5⟩ => ?_
    dsimp only at pc5 link5 sp5 g5 type5 value5 mem5
    subst pc5
    have b3 := b2.puts (q := [(0, r 1)]) (st := [(48, 8, a), (56, 8, b), (64, 8, c)]) le_rfl rfl
      rfl
    rw [← mem5] at b3
    refine b3.box code.error.box link5 (by decide) sp5 type5 value5 rfl (by decide) rfl
      (by decide) (by decide) (by omega) fun ⟨_, r6, m6⟩ pc6 sp6 g6 b4 _ => ?_
    dsimp only at pc6 sp6 g6 b4
    subst pc6
    have back := b4.words.get (off := 0) rfl
    rw [show f + word 0 = f from BitVec.add_zero _] at back
    refine .block (fails (code.text.now b4.stage.frame) code.text.1 sp6 back load)
      fun t ⟨pc, sp, g, err, mem⟩ =>
        k t _ _ _ pc sp (g.trans (g6.trans (g5.trans (g4.trans (g3.trans g2'))))) mem b4
          (by omega) ?_
    simp only [Verified, yes, Bool.false_eq_true, ↓reduceIte]
    rw [err]
    decide

end BtcLean.Impl.ISA.RV64
