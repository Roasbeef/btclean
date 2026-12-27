import BtcLean.Impl.ISA.RV64.CoreEvalAppend
import BtcLean.Impl.ISA.RV64.CoreEvalLoaded
import BtcLean.Impl.ISA.RV64.CoreEvalPushSite

/-!
  # A push of a vector in the frame on RV64

  Checked claims:
  * `spillSize` and `spillNext`: the slots for the size are free.
  * `Loaded.added`: a push does not change the vectors in the frame.
  * `Loaded.push`: the stack has one more element with the contents of the
    vector, and the vectors in the frame stay the same. At most two requests
    for storage are used.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out t slot ask copied small grew : Word}
  {E : EvalCall} {mine os : List (Word × Nat)} {k n room cap : Nat}
  {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare} {u : State}
  {post Fin : State → Prop} {spill : List (Word × Nat × Word)} {one two three : List (Nat × Word)}
  {tiny : Word → List (Nat × Word)}

/-- The slots that a push may use for a moment. -/
def SpillOnly (os : List (Word × Nat)) (spill : List (Word × Nat × Word)) : Prop :=
  (∀ o ∈ os, (∀ z ∈ stageSlots, SlotsApart o z) ∧ (∀ z ∈ spareSlots, SlotsApart o z) ∧
    (o.1 + 65776#64).toNat + o.2 ≤ 67520) ∧
  ∀ v ∈ spill, (v.1 + 65776#64).toNat + v.2.1 ≤ 67520 ∧
    SlotsApart (18446744073709547520#64, 4096) (v.1, v.2.1)

/-- The handlers keep the size of the contents in one of two free slots. -/
theorem spillSize {len : Nat} : SpillOnly [(120#64, 16)] [(120#64, 8, word len)] := by
  constructor <;> simp only [List.forall_mem_singleton] <;> decide

/-- This is the other one. -/
theorem spillNext {len : Nat} : SpillOnly [(120#64, 16)] [(128#64, 8, word len)] := by
  constructor <;> simp only [List.forall_mem_singleton] <;> decide

/-- The vector in the frame can be pushed. -/
theorem Loaded.item (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k m n old room last out cap rows vs []) (v : Spare)
    (own : v ∈ vs) :
    Item p H S E m out cap (E.sp + v.slot) v.ptr v.bytes.length v.bytes :=
  h.stage.slotItem fixed (h.vecs v own) (Spare.fit (h.slots v own)) (spare_even _ (h.slots v own))
    (fun z mem => spare_grow _ (h.slots v own) z mem)
    fun b own' => List.mem_append_right _ (Loaded.own own b own')

/-- The vectors in the frame stay the same while a push changes the stack. -/
theorem Loaded.added {heap : Memory} {out' : Word} {cap' j : Nat} {rows' : List StackRow}
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k m n old room last out cap rows vs [])
    (slots : SpillOnly os spill)
    (stage : Stage H S base start E mine j heap n old room last out' cap' rows'
      (vs.flatMap Spare.blocks))
    (keep : H.Keeps (appendRanges E out cap os) m heap) :
    Loaded H S base start E mine j heap n old room last out' cap' rows' vs [] := by
  refine h.keeps fixed stage keep ?_ ?_
  · intro r own v own'
    rcases List.mem_append.mp own with own | own
    · exact (h.item fixed v own').headerClear r own
    · obtain ⟨o, mem_, rfl⟩ := List.mem_map.mp own
      exact ((slots.1 o mem_).2.1 _ (h.slots v own')).spots
  · intro r own b own'
    obtain ⟨v, mem', inside⟩ := List.mem_flatMap.mp own'
    by_cases none : v.bytes.length = 0
    · rw [Spare.blocks, none, scriptBlocks_none] at inside
      exact absurd inside List.not_mem_nil
    rw [Spare.blocks, blocks_some none] at inside
    obtain rfl := List.mem_singleton.mp inside
    rcases List.mem_append.mp own with own | own
    · exact (h.item fixed v mem').contentsClear r own
    · obtain ⟨o, mem_, rfl⟩ := List.mem_map.mp own
      exact (((h.item fixed v mem').contentsAway).mono
        (fixed.frame.slot o.1 o.2 (slots.1 o mem_).2.2))

/-- The room for one push of an opcode that saw a stack of `i` elements. -/
theorem Loaded.ready {i : Nat} (h : Loaded H S base start E mine (k + (2 + share i)) m n old room
    last out cap rows vs []) (le : rows.length ≤ i + 2) : Loaded H S base start E mine
      (k + 1 + growth rows.length cap) m n old room last out cap rows vs [] :=
  h.less (by have := growth_share cap le; omega)

/-- A vector in the frame is pushed. -/
theorem Loaded.push (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine (k + 1 + growth rows.length cap) u.mem n old room last out cap
      rows vs [])
    (mem : ⟨slot, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520) (few : rows.length ≤ 4000256)
    (slots : SpillOnly os spill)
    (code : PushSite p E out cap rows.length (E.sp + slot) t bytes.length u ask copied small grew os
      spill one two three tiny Fin)
    (next : ∀ v out' cap' a, Fin v → Loaded H S base start E mine k v.mem n old room last out' cap'
      (rows ++ [⟨a, bytes.length, bytes⟩]) vs [] → Served p lib post v) :
    Served p lib post u := by
  by_cases full : rows.length = cap
  · obtain ⟨z, path, keep, hold, regs, pc, link, x10, x11, x12⟩ :=
      code.full full (h.stage.appending fixed ⟨(h.item fixed _ mem).source.first,
        (h.item fixed _ mem).source.last⟩)
    refine .code path ?_
    rw [growth_full full.ge] at h
    have h1 := h.changes fixed keep rfl (fun o own z own' => by
      obtain ⟨v, mem', rfl⟩ := List.mem_map.mp own'
      exact (slots.1 o own).2.1 _ (h.slots v mem')) (fun o own => (slots.1 o own).1)
      fun o own => (slots.1 o own).2.2
    refine h1.stage.grow fixed (h1.item fixed _ mem) ⟨pc, rfl, link, hold.all.1, fun _ _ => rfl⟩
      code.even.2.2 x10 x11 x12 full few short fun v array a site keep1 stage => ?_
    have h2 := h1.added fixed slots stage (keep1.mono fun r own => List.mem_append_left _ own)
    have source := (h2.item fixed _ mem).source
    have now := h2.stage.appending fixed ⟨source.first, source.last⟩
    rw [List.length_append, List.length_singleton] at now
    obtain ⟨y, path, memY, fin⟩ := code.after v.regs v.mem _ _ now (hold.back site)
      (regs.back site fun v mem => code.kept v (by simp [mem]))
    rw [← site.pc] at path
    exact .code path (next y array _ a fin (memY ▸ h2))
  · exact h.stage.append fixed (h.item fixed _ mem) short few
      ⟨fun o own => ⟨(slots.1 o own).1, (slots.1 o own).2.2,
        ((slots.1 o own).2.1 _ (h.slots _ mem)).spots⟩, slots.2⟩ (code.code full)
      fun v out' cap' a fin keep stage => next v out' cap' a fin
        (h.added fixed slots stage keep)

/-- The vector at the head of the list is released. The code from `u` calls the
release unless the vector is empty. In both cases `Fin` holds in the end. The
values `vals` stay in registers over the call. -/
theorem Loaded.free {back : Word} {vals : List (Nat × Word)}
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap rows (⟨slot, t, bytes⟩ :: vs)
      []) (short : bytes.length ≤ 520) (even : back.toNat % 2 = 0)
    (kept : ∀ v ∈ vals, v.1 ∈ saved)
    (enter : Linked p u.mem → Room p 65776 1744 0 E.sp → readLE u.mem (E.sp + slot) 8 = t →
      readLE u.mem (E.sp + slot + 16#64) 8 = t + word bytes.length →
      (bytes.length = 0 ↔ t = 0) → CheckedArrives p u fun v => v.mem = u.mem ∧
        if bytes.length = 0 then Fin v else EvalHold E v.regs ∧ Regs vals v.regs ∧
          v.pc = (HeapService.delete).base ∧ v.regs 1 = back ∧ v.regs 10 = t ∧
          v.regs 11 = word bytes.length)
    (after : ∀ r m, Linked p m → EvalHold E r → Regs vals r →
      CheckedArrives p ⟨back, r, m⟩ fun v => v.mem = m ∧ Fin v)
    (next : ∀ v, Fin v → Loaded H S base start E mine k v.mem n old room last out cap rows vs [] →
      Served p lib post v) : Served p lib post u := by
  have vec := h.vecs _ List.mem_cons_self
  have linked := fixed.linked.work fixed.ses h.stage.work
  have rest_ : Loaded H S base start E mine k u.mem n old room last out cap rows vs
      (scriptBlocks t bytes.length) :=
    ⟨by simpa [Spare.blocks] using h.stage, fun v own => h.vecs v (List.mem_cons_of_mem _ own),
      fun v own => h.slots v (List.mem_cons_of_mem _ own),
      (List.nodup_cons.mp (by simpa using h.nodup)).2⟩
  obtain ⟨z, path, memZ, rest⟩ := enter linked (fixed.frame.room fixed.ses) vec.first vec.stop
    vec.null
  refine .code path ?_
  rw [← memZ] at rest_
  by_cases none : bytes.length = 0
  · rw [ite_eq_left none] at rest
    rw [none, scriptBlocks_none] at rest_
    exact next z rest rest_
  · rw [ite_eq_right none] at rest
    obtain ⟨hold, regs, pc, link, x10, x11⟩ := rest
    rw [blocks_some none] at rest_
    refine rest_.destroy fixed ⟨pc, rfl, link, hold.all.1, fun _ _ => rfl⟩ even x10 x11
      (by omega) fun v site _ done => ?_
    obtain ⟨w, more, memW, fin⟩ := after v.regs v.mem
      (fixed.linked.work fixed.ses done.stage.work) (hold.back site) (regs.back site kept)
    rw [← site.pc] at more
    exact .code more (next w fin (memW ▸ done))

end BtcLean.Impl.ISA.RV64.CoreEval
