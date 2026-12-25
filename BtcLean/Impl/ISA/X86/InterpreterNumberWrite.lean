import BtcLean.Impl.ISA.X86.InterpreterNumberEnd

/-!
  # The call of CScriptNum::serialize on x86-64

  The handlers of the arithmetic opcodes turn their result into bytes. The
  result is a vector in the frame of EvalScript, whose block is a temporary
  block of the handler.

  Checked claims:
  * The vector holds the minimal encoding of the number.
  * Zero gives an empty vector without a block.
  * The other slots of the frame keep their values.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script.ScriptNum (magnitudeBytes encode)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out back o : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop} {v : Int}

/-- A small number becomes a byte vector in a slot of the frame. -/
theorem Stage.serializeCall (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start fs E) (place : Upper (o, 24))
    (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z)
    (h : Stage H S base start E mine (k + 4) u.mem n old room last out cap rows temp)
    (call : Calling E.sp fs g m coreAMD64ScriptNumBase back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (at_ : u.regs 7 = E.sp + o)
    (value : u.regs 6 = BitVec.ofInt 64 v) (small : v.natAbs < 2 ^ 32)
    (next : ∀ w d c, CallSite E.sp fs g back w → ByteVector w.mem (E.sp + o) d c (encode v) →
      UpperKept E (o, 24) u.mem w.mem →
      Stage H S base start E mine k w.mem n old room last out cap rows
        (scriptBlocks d c ++ temp) → Served p lib post w) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linkAt := call.link
  rw [call.top, linkSlot_eq] at linkAt
  have canary {j : Nat} {blocks : List (Word × Nat)} {heap : Memory}
      (work : HeapWork H S base heap blocks j) : readLE heap (fs + 40#64) 8 = E.guard :=
    (fixed.ses.canary work).trans fixed.guard
  -- the epilogue
  have leave : NumberDone p H lib post S base start fs E mine k n old room last out cap rows temp g
      back o u.mem (encode v) := by
    intro w d c header df b written stage
    obtain ⟨pcW, r, f, m0, fsW⟩ := w
    obtain ⟨pc, tls, top, -, first, end_, stop⟩ := header
    dsimp only at *
    subst pc tls
    obtain ⟨-, t, path, pc, top, kept, tls, mem⟩ := numberLeave (f := f) (r := r)
      (numeric.writer fixed stage) room' top user (canary stage.work) fixed.ses.tls b.words
    have := written.small
    exact .code path (next t d c ⟨pc, top, kept, tls, path.direction.trans df⟩ (mem ▸
      ⟨first, end_, stop, written.fits, by omega, written.null, written.data⟩) (mem ▸ b.frame)
      (mem ▸ stage))
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, rfl, mem, top, kept⟩ := call
  dsimp only at *
  rw [linkSlot_eq] at top
  have fitEnter : ∀ q ∈ writerSlots, (q.1 + 65760#64).toNat + q.2 ≤ 67616 := by decide
  have lowEnter : ∀ q ∈ writerSlots, Lower q := by decide
  have own {t : Memory} (keep : Changes (spots E.sp writerSlots) m0 t) :
      H.Keeps (spots E.sp writerSlots) m0 t ∧ UpperKept E (o, 24) m0 t :=
    have keep' := .changes keep (fixed.frame.owned h.work fitEnter)
    ⟨keep', h.upperKept fixed keep' fun r mem => by
      obtain ⟨q, own, rfl⟩ := List.mem_map.mp mem
      exact .inr (.inr ⟨q, rfl, .inr (lowEnter q own)⟩)⟩
  have words {t : Memory} (saved : Slots t E.sp (moveSaved r E.guard back)) :
      Slots t E.sp (moveSaved g E.guard back) := by
    have kept' := calleeSaved_all.mp kept
    simp only [moveSaved, ← kept'.1, ← kept'.2.1, ← kept'.2.2.1, ← kept'.2.2.2.1, ← kept'.2.2.2.2.1,
      ← kept'.2.2.2.2.2]
    exact saved
  have noBlock : scriptBlocks (0 : Word) 0 = [] := by simp [scriptBlocks]
  by_cases none : v = 0
  · subst none
    obtain ⟨-, t, path, pc, tls, top, at1, r12, x0, x1, keep, saved⟩ := numberZero (f := f)
      (guard := E.guard) (numeric.writer fixed h) room' top linkAt (canary h.work) fixed.ses.tls
      (fixed.frame.guard fixed.ses) at_ (value.trans (by decide))
    have stage1 := h.changes fixed keep (by decide) fitEnter
    obtain ⟨pcT, r1, f1, m1, fsT⟩ := t
    dsimp only at *
    subst pc tls
    obtain ⟨-, w, path2, pc, tls, regs, keep2, first, end_, stop⟩ := numberEmpty (f := f1)
      (fs := fsT) (numeric.writer fixed stage1) at1 x0 x1
      (span_part fixed.ses.write (fixed.frame.slot o 24 place.fit) (by decide : 24 < 2 ^ 47))
    have fit : ∀ q ∈ [(o, 24)], (q.1 + 65760#64).toNat + q.2 ≤ 67616 :=
      List.forall_mem_singleton.mpr place.fit
    have keep' : H.Keeps (spots E.sp [(o, 24)]) m1 w.mem :=
      .changes keep2 (fixed.frame.owned stage1.work fit)
    have zero : (0 : Word) = 0 + word 0 := by decide
    have each : ∀ r ∈ spots E.sp [(o, 24)], Apart r S ∨ Part r (E.vec, 24) ∨
        ∃ q, r = (E.sp + q.1, q.2) ∧ q = (o, 24) := fun r mem =>
      .inr (.inr ⟨_, List.mem_singleton.mp mem, rfl⟩)
    refine .code (path.trans path2) (leave w 0 0 ⟨pc, tls, (congrFun regs 4).trans top,
      (congrFun regs 12).trans r12, first, by rw [end_]; simp [word], stop.trans zero⟩
      (path2.direction.trans (path.direction.trans df)) ⟨?_, ?_⟩ ?_ ?_)
    · exact stage1.savedKept fixed (words saved) keep' place (sign_scratch g E.guard).words
        fun r mem => (each r mem).imp_right (Or.imp_right fun ⟨q, eq, at_⟩ => ⟨q, eq, .inl at_⟩)
    · exact (own keep).2.trans (stage1.upperKept fixed keep' fun r mem =>
        (each r mem).imp_right (Or.imp_right fun ⟨q, eq, at_⟩ => ⟨q, eq, .inl at_⟩))
    · exact ⟨by simp [ShaReply.argument, word], by simp, by decide, by simp⟩
    · rw [noBlock]
      exact (stage1.changes (os := [(o, 24)]) fixed keep2
        (List.forall_mem_singleton.mpr free) fit).fewer
  · obtain ⟨-, t, path, pc, tls, held, three, spill, keep, saved⟩ := numberStart (f := f)
      (guard := E.guard) (numeric.writer fixed h) room' top linkAt (canary h.work) fixed.ses.tls
      (fixed.frame.guard fixed.ses) at_ value small none
    have stage1 := h.changes fixed keep (by decide) fitEnter
    refine .code path (Stage.numberLoop (d := 0) (cap := 0) (digits := []) (z := (o, 24)) numeric
      fixed place (by rw [noBlock]; exact stage1)
      ⟨List.forall_mem_cons.mpr ⟨spill, words saved⟩, (own keep).2⟩
      ⟨by simp [ShaReply.argument, word], by simp, by decide, by simp⟩
      (Int.natAbs_ne_zero.mpr none) (small.trans_le (by decide)) (by decide) pc tls held three
      (path.direction.trans df) fun t d c pc tls held written df b stage =>
        stage.numberEnd numeric fixed place free b none small written pc tls held df leave)

end BtcLean.Impl.ISA.X86.Interpreter
