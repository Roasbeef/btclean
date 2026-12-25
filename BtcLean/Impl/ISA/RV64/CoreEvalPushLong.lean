import BtcLean.Impl.ISA.RV64.CoreEvalPushSpare

/-!
  # A push that keeps the source in the frame over memmove on RV64

  The push of OP_OVER releases the source right after the copy. It stores the
  address of its block in the frame before the call to memmove, after it has
  written the new header. `AppendCode` has no such store.

  Checked claims:
  * `Loaded.pushLong`: with room for a header the stack has one more element
    with the contents of the vector, which has more than one byte. The vectors
    in the frame stay the same. One request for storage is used.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The code of a push of more than one byte into a stack with room. The two
calls return to `ask` and `copied`. The address of the contents is at `spill`
in the frame during the copy. The values `one` and `two` are in registers over
the calls. In the end `Fin` holds. -/
structure LongPush (p : Permissions) (E : EvalCall) (out : Word) (cap n : Nat) (item ptr : Word)
    (len : Nat) (u : State) (ask copied spill : Word) (one two : List (Nat × Word))
    (Fin : State → Prop) : Prop where
  /-- The return addresses are even. -/
  even : ask.toNat % 2 = 0 ∧ copied.toNat % 2 = 0
  /-- The values are in callee-saved registers. -/
  kept : ∀ v ∈ one ++ two, v.1 ∈ saved
  /-- The next header is cleared, and a block is requested. -/
  enter : Appending p E out cap n item ptr len u.mem → AppendRoom p E out cap n item →
    CheckedArrives p u fun t => Changes [(placeAt out n, 24)] u.mem t.mem ∧ EvalHold E t.regs ∧
      Regs one t.regs ∧ t.pc = (HeapService.new).base ∧ t.regs 1 = ask ∧ t.regs 10 = word len
  /-- The new block goes to X15. -/
  taken : ∀ r m, Linked p m → CheckedArrives p ⟨ask, r, m⟩ fun t =>
    t = ⟨ask + 2#64, put r 15 (r 10), m⟩
  /-- The header names the block, and the copy starts. -/
  hold : ∀ r m b, Appending p E out cap n item ptr len m → AppendRoom p E out cap n item →
    EvalHold E r → Regs one r → r 15 = b → CheckedArrives p ⟨ask + 2#64, r, m⟩ fun t =>
      t.mem = storeLE 8 (placed m (placeAt out n) b len) (E.sp + spill) ptr ∧ EvalHold E t.regs ∧
      Regs two t.regs ∧ t.pc = (HeapService.move).base ∧ t.regs 1 = copied ∧ t.regs 10 = b ∧
      t.regs 11 = ptr ∧ t.regs 12 = word len
  /-- The element becomes part of the stack. -/
  finish : ∀ r m b, Appending p E out cap n item ptr len m → AppendRoom p E out cap n item →
    readLE m (E.sp + spill) 8 = ptr → EvalHold E r → Regs two r → r 10 = b →
    CheckedArrives p ⟨copied, r, m⟩ fun t =>
      t.mem = pushed m E.vec (placeAt out n) b len ∧ Fin t

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap out' : Memory} {cell old out t slot ask copied spill : Word}
  {E : EvalCall} {mine temp os news rs : List (Word × Nat)} {k n room cap : Nat}
  {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare} {u : State}
  {post Fin : State → Prop} {one two : List (Nat × Word)}

/-- Changes on the stacks, in the slots and in the new block keep the bound. -/
private theorem longTrail (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (trail : HeapTrail H (appendRanges E out cap os) heap m news) (some : rows.length < cap)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520) (keep : Changes rs m out')
    (inside : ∀ r ∈ rs, r ∈ news ∧ r ∈ temp ∨ r = callRange E.sp ∨ r = (nextPlace out rows, 24) ∨
      r = (E.vec + 8#64, 8) ∨ r ∈ spots E.sp os) :
    HeapTrail H (appendRanges E out cap os) heap out' news := by
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  have pos : 24 * cap ≠ 0 := by omega
  refine trail.changes keep (fun r own => ?_) fun r own => ?_
  · rcases inside r own with ⟨-, own⟩ | rfl | rfl | rfl | own
    · exact h.tempOwned own
    · exact h.work.owned ⟨S, List.mem_cons_self, fixed.frame.slot _ _ (by decide)⟩
    · exact h.work.owned ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩
    · exact h.work.owned ⟨S, List.mem_cons_self, (vecEnd E).trans fixed.inside⟩
    · exact fixed.frame.owned h.work fit r own
  · rcases inside r own with ⟨own, -⟩ | rfl | rfl | rfl | own
    · exact ⟨r, List.mem_append_right _ own, .refl⟩
    · exact ⟨growRange (E.sp - 112#64), by simp [appendRanges, growRanges], callRange_grow⟩
    · exact ⟨(out, 24 * cap), by simp [appendRanges, growRanges, blocks_some pos], part⟩
    · exact ⟨(E.vec, 24), by simp [appendRanges, growRanges], vecEnd E⟩
    · exact ⟨r, by simp [appendRanges, own], .refl⟩

/-- A vector of more than one byte in the frame is pushed. -/
theorem Loaded.pushLong (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine (k + 1) u.mem n old room last out cap rows vs [])
    (mem : ⟨slot, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520) (some : rows.length < cap)
    (many : 1 < bytes.length) (slots : SpillOnly [(spill, 8)] [(spill, 8, t)])
    (code : LongPush p E out cap rows.length (E.sp + slot) t bytes.length u ask copied spill one two
      Fin)
    (next : ∀ v a, Fin v → Loaded H S base start E mine k v.mem n old room last out cap
      (rows ++ [⟨a, bytes.length, bytes⟩]) vs [] → Served p lib post v) :
    Served p lib post u := by
  have source := h.item fixed _ mem
  dsimp only at source
  have none : bytes.length ≠ 0 := by omega
  have ranges := h.stage.appendRoom fixed some source
  have fit : ∀ o ∈ [(spill, 8)], (o.1 + 65776#64).toNat + o.2 ≤ 67520 :=
    fun o own => (slots.1 o own).2.2
  have gap : ∀ o ∈ [(spill, 8)], Part (E.sp + o.1, o.2) S ∧
      Apart (E.sp + o.1, o.2) (E.sp + slot, 24) := fun o own =>
    ⟨fixed.frame.slot o.1 o.2 (fit o own), ((slots.1 o own).2.1 _ (h.slots _ mem)).spots⟩
  have h0 := h.stage
  obtain ⟨z, path, keep, hold, regs, pc, link, x10⟩ :=
    code.enter (h0.appending fixed ⟨source.source.first, source.source.last⟩) ranges
  refine .code path ?_
  have trail1 : HeapTrail H (appendRanges E out cap [(spill, 8)]) u.mem z.mem [] :=
    longTrail fixed h0 .start some fit keep fun r own => .inr (.inr (.inl
      (List.mem_singleton.mp own)))
  have h1 := h0.placed (os := []) fixed some keep (by simp) (by simp)
  refine h1.ask (k := k) fixed ⟨pc, rfl, link, hold.all.1, fun _ _ => rfl⟩ code.even.1 x10
    (by omega) (by unfold heapLimit; omega) fun v site effect h2 => ?_
  have trail2 := trail1.grant effect (List.forall_mem_singleton.mpr
    ⟨growRange (E.sp - 112#64), by simp [appendRanges, growRanges], callRange_grow⟩)
  obtain ⟨y, path, eq⟩ := code.taken v.regs v.mem (fixed.linked.work fixed.ses h2.work)
  rw [← site.pc] at path
  refine .code path ?_
  subst eq
  have now := source.kept gap trail2.keeps
  have regsV : Regs one (put v.regs 15 (v.regs 10)) := fun w mem => by
    have held := code.kept w (by simp [mem])
    have other : w.1 ≠ 15 := by rintro eq; rw [eq] at held; simp [saved] at held
    simpa [put_apply, other] using
      (regs.back site fun v mem => code.kept v (by simp [mem])) w mem
  obtain ⟨w, path, memW, holdW, regsW, pcW, linkW, w10, w11, w12⟩ := code.hold _ v.mem (v.regs 10)
    (h2.appending fixed ⟨now.1, now.2.1⟩) ranges
    ((hold.back site).keep (by simp [evalKept, put_apply])) regsV (by simp [put_apply])
  refine .code path ?_
  obtain ⟨keepP, first3, stop3, -⟩ := (h2.appending fixed ⟨now.1, now.2.1⟩).headed ranges
    (heap := placed v.mem (placeAt out rows.length) (v.regs 10) bytes.length) rfl
  have hp := h2.placed (os := []) fixed some keepP (by simp) (by simp)
  have keepS : Changes [(E.sp + spill, 8)]
      (placed v.mem (placeAt out rows.length) (v.regs 10) bytes.length) w.mem := by
    rw [memW]
    exact .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  have keep3 : Changes ((placeAt out rows.length, 24) :: spots E.sp [(spill, 8)]) v.mem w.mem :=
    (keepP.mono (by simp)).trans (keepS.mono (by simp [spots]))
  have h3 := h2.placed (os := [(spill, 8)]) fixed some keep3 (fun o own => (slots.1 o own).1) fit
  have trail3 := longTrail fixed h2 trail2 some fit keep3 fun r own => by
    rcases List.mem_cons.mp own with rfl | own
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inr own)))
  have spilled : readLE w.mem (E.sp + spill) 8 = t := by rw [memW]; exact X86.StackReads.eight ..
  refine h3.copy fixed ⟨pcW, rfl, linkW, holdW.all.1, fun _ _ => rfl⟩ code.even.2 (by omega) w10 w11
    w12 source.contents source.contentsAway fun y site' x10Y keepY same h4 => ?_
  have trail4 := longTrail (rs := (v.regs 10, bytes.length) :: [callRange E.sp]) fixed h3 trail3
    some fit (by simpa [spots, callRange] using keepY) fun r own => by
      rcases List.mem_cons.mp own with rfl | own
      · exact .inl ⟨List.mem_cons_self, List.mem_cons_self⟩
      · exact .inr (.inl (List.mem_singleton.mp own))
  have low : Part (callRange E.sp) S := fixed.frame.slot _ _ (by decide)
  have reads (o : Word) (i : Nat) (fits_ : o.toNat + i ≤ 24) :=
    hp.placeRead some (rs := [(v.regs 10, bytes.length), callRange E.sp, (E.sp + spill, 8)])
      ((keepS.mono (by simp)).trans (keepY.mono (by simp [spots, callRange])))
      (by simpa using ⟨.inl low, .inl (gap _ (List.mem_singleton_self _)).1⟩) o i fits_
  have read0 := reads 0#64 8 (by decide)
  rw [BitVec.add_zero] at read0
  have own := h3.tempAway (List.mem_cons_self)
  have spilled' : readLE y.mem (E.sp + spill) 8 = t := (keepY.read (Clear.apart
    (r := (E.sp + spill, 8)) (List.forall_mem_cons.mpr ⟨own.mono_right
      (gap _ (List.mem_singleton_self _)).1, List.forall_mem_singleton.mpr
        (slots.2 _ (List.mem_singleton_self _)).2.spots⟩))).trans spilled
  have late := source.kept gap trail4.keeps
  obtain ⟨x, path, memX, fin⟩ := code.finish y.regs y.mem (v.regs 10)
    (h4.appending fixed ⟨late.1, late.2.1⟩) ranges spilled' (holdW.back site')
    (regsW.back site' fun v mem => code.kept v (by simp [mem])) x10Y
  rw [← site'.pc] at path
  obtain ⟨keepX, written⟩ := Appending.written ranges (read0.trans first3)
    ((reads 16#64 8 (by decide)).trans stop3) memX
  have trail5 := longTrail fixed h4 trail4 some fit keepX (by simp [nextPlace, placeAt])
  have h4' : Stage H S base start E mine k y.mem n old room last out cap rows
      (scriptBlocks (v.regs 10) bytes.length ++ vs.flatMap Spare.blocks) := by
    rw [blocks_some none]
    exact h4
  exact .code path (next x _ fin (h.added fixed slots (h4'.publish (os := []) fixed some
    keepX (by simp) (by simp) written.1 written.2.1
    written.2.2.1 rfl ⟨fun eq => absurd eq none, fun eq => absurd eq effect.nonzero⟩ short
    (same.trans (source.kept gap trail3.keeps).2.2) written.2.2.2) trail5.keeps))

end BtcLean.Impl.ISA.RV64.CoreEval
