import BtcLean.Impl.ISA.RV64.ExecuteVerifyError
import BtcLean.Impl.ISA.RV64.GoBox
import BtcLean.Impl.ISA.RV64.GoConcat
import BtcLean.Impl.ISA.RV64.OpCheckSigPops
import BtcLean.Impl.ISA.RV64.ScriptHashVerifyCode
import BtcLean.Impl.ISA.RV64.ScriptHashVerifying

/-!
  # The end of OP_EQUALVERIFY on RV64

  Checked claims:
  * A true Boolean leads to a nil return to the dispatcher.
  * A false Boolean leads to the return of a script error.
  * Everything else that the callers use is unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {post : State → Prop}
  {I : Word → Prop} {m heap : Memory} {r : Nat → Word} {vm main g ret op : Word} {d cost : Nat}

/-- A true Boolean leads to a nil return. -/
theorem verifyPass (f : GoFrame p H a g I m m) (slots : 168 ≤ a.top) (code : VerifyCode p I m)
    (h : Verifying p H a g ret op I vm main d cost m heap) (even : ret &&& ~~~1 = ret)
    (top : r 2 = a.sp) (thread : r 27 = g) (yes : r 10 = 1) (nil : r 11 = 0)
    (next : ∀ t, t.pc = ret → t.regs 2 = a.sp + 120 → t.regs 27 = g →
      t.regs 10 = 0 ∧ t.regs 11 = 0 → t.mem = heap → Served p lib post t) :
    Served p lib post ⟨btcdRV64AbstractVerifyBase + 54, r, heap⟩ := by
  have zero : a.sp + word 0 = a.sp := BitVec.add_zero _
  refine Served.block (OpCheckSig.returns_arrive (verifyMatch
    (h.left.frame.mapped code.helper.2.1 code.helper.2.2) code.helper.1 top nil yes
    (zero ▸ h.inner) (by decide) (zero ▸ f.load (off := 0) (by omega) (by decide)))) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at1, sp1, g1, mem1, tag1, val1⟩
  dsimp only at at1 sp1 g1 mem1 tag1 val1
  subst pc m1
  refine Served.block (OpCheckSig.returns_arrive (leaveVerify
    (h.left.frame.mapped code.outer.2.1 code.outer.2.2) code.outer.1 sp1 h.back even
    (f.load (off := 72) (by omega) (by decide)))) ?_
  rintro t ⟨pc, sp, g2, mem, tag, val⟩
  exact next t pc (sp.trans (BitVec.add_assoc _ _ _)) (g2.trans (g1.trans thread))
    ⟨tag.trans tag1, val.trans val1⟩ mem

/-- A false Boolean leads to the return of a script error. -/
theorem verifyFail (concats : Concats p lib H) (boxes : Boxes p lib H)
    (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (items : GoOwned p H a I main (24 * 1003) m)
    (deep : 184 ≤ a.depth) (slots : 168 ≤ a.top) (lt : d < 1003) (code : VerifyCode p I m)
    (h : Verifying p H a g ret (Tokenizer.record btcdRV64OpcodesBase 136) I vm main d cost m heap)
    (even : ret &&& ~~~1 = ret)
    (top : r 2 = a.sp) (thread : r 27 = g) (no : r 10 = 0) (nil : r 11 = 0)
    (room : cost + H.charge 21 + H.charge 24 ≤ H.room m)
    (next : ∀ t, t.pc = ret → t.regs 2 = a.sp + 120 → t.regs 27 = g →
      t.regs 10 = btcdRV64ErrorITabBase →
      Left p H a g I vm main d (cost + H.charge 21 + H.charge 24) m t.mem → Served p lib post t) :
    Served p lib post ⟨btcdRV64AbstractVerifyBase + 54, r, heap⟩ := by
  have zero : a.sp + word 0 = a.sp := BitVec.add_zero _
  have area : Span p.writable a.sp 168 := by
    have := f.held.high (off := 0) (n := 168) f.held.write (by omega)
    rwa [zero] at this
  obtain ⟨recordRead, recordMine, name, size⟩ := code.record
  -- The message.
  refine Served.block (verifyMismatch (sp := a.sp)
    (h.left.frame.mapped code.helper.2.1 code.helper.2.2) code.helper.1
    (h.left.frame.mapped code.joinJump.2.1 code.joinJump.2.2) code.joinJump.1 top nil no
    h.record
    ((h.left.frame.read (by simpa using recordMine.field 8 8 (by decide))).trans name)
    ((h.left.frame.read (by simpa using recordMine.field 16 8 (by decide))).trans size)
    (f.load (off := 80) (by omega) (by decide))
    ⟨by decide +kernel, by simpa using recordRead.field 8 8 (by decide)⟩
    ⟨by decide +kernel, by simpa using recordRead.field 16 8 (by decide)⟩) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at1, link1, sp1, g1, a1, b1, c1, d1, e1, mem1⟩
  dsimp only at at1 link1 sp1 g1 a1 b1 c1 d1 e1 mem1
  subst pc m1
  have charge : (r1 12).toNat + (r1 14).toNat = 21 := by rw [c1, e1]; rfl
  have ask : ConcatCall p ⟨btcdRV64ConcatString2Base, r1, heap⟩ := {
    pc := rfl
    loaded := h.left.frame.mapped code.join.2.1 code.join.2.2
    even := by dsimp only; rw [link1]; decide
    fresh := a1
    first := by dsimp only; rw [b1, c1]; exact code.text.1
    second := by dsimp only; rw [d1, e1]; exact code.text.2 }
  refine concats.enter ask (by
    have := h.left.grown.room
    dsimp only
    rw [charge]
    omega) ?_
  rintro ⟨pc, r2, m2⟩ at2 reply
  obtain ⟨sp2, g2, grown2, kept2⟩ := reply
  dsimp only at at2 sp2 g2 grown2 kept2
  rw [link1] at at2
  rw [charge] at grown2
  rw [sp1] at sp2 kept2
  subst pc
  have words2 (k : Nat) (gap : k + 8 ≤ 8 ∨ 48 ≤ k) (hk : k + 8 ≤ 168) :
      readLE m2 (a.sp + word k) 8 = readLE heap (a.sp + word k) 8 :=
    keep_word (n := 40) h.left.frame kept2 gap (by omega) (by omega)
  have left2 : Left p H a g I vm main d (cost + H.charge 21) m m2 :=
    h.left.call f own items deep slots lt grown2
      (fun x safe far _ _ => kept2 x safe (off_part (k := 8) (n := 40) (by decide) far))
      (words2 120 (by decide) (by decide))
  -- The error value.
  refine Served.block (verifyBox (sp := a.sp)
    (left2.frame.mapped code.helper.2.1 code.helper.2.2) code.helper.1
    (left2.frame.mapped code.boxJump.2.1 code.boxJump.2.2) code.boxJump.1
    (f.text code.helper.2.1 (by omega)) (f.text code.boxJump.2.1 (by omega))
    (by simpa using area.field 0 72 (by decide)) f.aligned sp2
    (f.load (off := 96) (by omega) (by decide))
    ((words2 96 (by decide) (by decide)).trans h.code)) ?_
  rintro ⟨pc, r3, m3⟩ ⟨at3, link3, sp3, g3, a3, b3, mem3⟩
  dsimp only at at3 link3 sp3 g3 a3 b3 mem3
  subst pc
  have frame3 : Framed m2 m3 (a.sp + word 48) 24 := by
    have eq : verifyError m2 a.sp 21 (r2 10) (r2 11) =
        storeLE 8 (storeLE 8 (storeLE 8 m2 (a.sp + word 48 + 0) 21) (a.sp + word 48 + 8) (r2 10))
          (a.sp + word 48 + 16) (r2 11) := by
      simp only [verifyError, word, BitVec.add_assoc]
      rfl
    rw [mem3, eq]
    exact Framed.write (by decide) (Framed.write (by decide)
      (Framed.write (by decide) fun _ _ _ => rfl))
  have words3 (k : Nat) (gap : k + 8 ≤ 48 ∨ 72 ≤ k) (hk : k + 8 ≤ 168) :
      readLE m3 (a.sp + word k) 8 = readLE m2 (a.sp + word k) 8 :=
    frame3 _ _ (f.clear (l := 48) (n := 24) (off := k) (k := 8) (by omega) (by omega) (by omega))
  have left3 : Left p H a g I vm main d (cost + H.charge 21) m m3 :=
    left2.step f own items deep slots lt (fun x far _ _ => byte_of_read
      (frame3 _ _ (at_byte (off_part (k := 48) (n := 24) (by decide) far))))
      (words3 120 (by decide) (by decide))
  have box : BoxCall p ⟨btcdRV64ConvTBase, r3, m3⟩ := {
    pc := rfl
    loaded := left3.frame.mapped code.box.2.1 code.box.2.2
    even := by dsimp only; rw [link3]; decide
    type := ⟨a3.trans (by decide +kernel), left3.frame.mapped code.error.2.1 code.error.2.2⟩
    read := code.error.1
    value := by
      dsimp only
      rw [b3]
      have part := f.held.high (off := 48) (n := 24) f.held.read (by omega)
      refine ⟨?_, part⟩
      have := area.1
      have := f.aligned
      rw [BitVec.toNat_add]
      simp only [BitVec.reduceToNat]
      omega }
  refine boxes.enter box (by have := f.held.deep; dsimp only; rw [sp3]; omega)
    (by have := left3.grown.room; dsimp only; omega) ?_
  rintro ⟨pc, r4, m4⟩ at4 reply
  have sp4 := reply.stack
  have g4 := reply.thread
  have grown4 := reply.grown
  have kept4 := reply.kept
  dsimp only at at4 sp4 g4 grown4 kept4
  rw [link3] at at4
  rw [sp3] at sp4 kept4
  subst pc
  have words4 (k : Nat) (gap : k + 8 ≤ 8 ∨ 24 ≤ k) (hk : k + 8 ≤ 168) :
      readLE m4 (a.sp + word k) 8 = readLE m3 (a.sp + word k) 8 :=
    keep_word (n := 16) left3.frame kept4 gap (by omega) (by omega)
  have left4 : Left p H a g I vm main d (cost + H.charge 21 + H.charge 24) m m4 :=
    left3.call f own items deep slots lt grown4
      (fun x safe far _ _ => kept4 x safe (off_part (k := 8) (n := 16) (by decide) far))
      (words4 120 (by decide) (by decide))
  have all (k : Nat) (gap : k + 8 ≤ 8 ∨ 72 ≤ k) (hk : k + 8 ≤ 168) :
      readLE m4 (a.sp + word k) 8 = readLE heap (a.sp + word k) 8 :=
    (words4 k (by omega) hk).trans ((words3 k (by omega) hk).trans (words2 k (by omega) hk))
  -- Both frames return.
  refine Served.block (OpCheckSig.returns_arrive (verifyReject (sp := a.sp)
    (left4.frame.mapped code.helper.2.1 code.helper.2.2) code.helper.1 sp4
    (zero ▸ (all 0 (by decide) (by decide)).trans h.inner) (by decide)
    (zero ▸ f.load (off := 0) (by omega) (by decide)))) ?_
  rintro ⟨pc, r5, m5⟩ ⟨at5, sp5, g5, mem5, tag5, -⟩
  dsimp only at at5 sp5 g5 mem5 tag5
  subst pc m5
  refine Served.block (OpCheckSig.returns_arrive (leaveVerify
    (left4.frame.mapped code.outer.2.1 code.outer.2.2) code.outer.1 sp5
    ((all 72 (by decide) (by decide)).trans h.back) even
    (f.load (off := 72) (by omega) (by decide)))) ?_
  rintro t ⟨pc, sp, g6, mem, tag, -⟩
  refine next t pc (sp.trans (BitVec.add_assoc _ _ _))
    (g6.trans (g5.trans (g4.trans (g3.trans (g2.trans (g1.trans thread))))))
    (tag.trans tag5) (mem ▸ left4)

end BtcLean.Impl.ISA.RV64.ScriptHash
