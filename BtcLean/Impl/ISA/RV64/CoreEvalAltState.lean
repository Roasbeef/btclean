import BtcLean.Impl.ISA.RV64.CoreEvalFrame

/-!
  # Changes of the alternative stack on RV64

  OP_TOALTSTACK and OP_FROMALTSTACK change the header of the alternative
  stack in the frame and the blocks behind it. The payload, the main stack
  and the other local variables stay as they are.

  Checked claims:
  * `Between.withAlt`: after such a change the state is in place with the new
    alternative stack.
  * `Between.quiet`: calls and other steps below the local variables keep the
    state.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open BtcLean.Script (ExecState)
open StackBlock (spots)

/-- The slots of the state without the header of the alternative stack. -/
def sideSlots : List (Word × Nat) :=
  [(24#64, 48), (72#64, 8), (80#64, 40), (188#64, 4), (208#64, 8), (312#64, 24), (1624#64, 8),
    (1640#64, 104)]

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell out : Word} {E : EvalCall}
  {mine mine' rs os : List (Word × Nat)} {k j cap : Nat} {rows : List StackRow} {s : ExecState}
  {L : Layout} {stack : List (List UInt8)}

/-- Three variables belong to the alternative stack. The others are the same
for both states. -/
private theorem alt_cells {P : Word × Nat × Word → Prop} {M : Layout}
    (still : ∀ v ∈ (E.during s L).cells, (∃ z ∈ sideSlots, (v.1 - z.1).toNat + v.2.1 ≤ z.2) → P v)
    (first : P (336#64, 8, M.altOut))
    (last : P (344#64, 8, M.altOut + word (24 * M.altRows.length)))
    (stop : P (352#64, 8, M.altOut + word (24 * M.altCap))) :
    ∀ v ∈ (E.during { s with altStack := stack } M).cells, P v := by
  simp only [EvalCall.cells, List.forall_mem_cons] at still ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -, -, -, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, -⟩ := still
  exact ⟨h1 (by decide), h2 (by decide), h3 (by decide), h4 (by decide), h5 (by decide),
    h6 (by decide), h7 (by decide), h8 (by decide), h9 (by decide), h10 (by decide),
    h11 (by decide), h12 (by decide), h13 (by decide), first, last, stop, h17 (by decide),
    h18 (by decide), h19 (by decide), h20 (by decide), h21 (by decide), h22 (by decide),
    h23 (by decide), h24 (by decide), h25 (by decide), h26 (by decide), h27 (by decide),
    h28 (by decide), h29 (by decide), h30 (by decide), by simp⟩

/-- Steps that only change the alternative stack lead to the state with the
new one. They may also use the blocks `mine`. -/
theorem Between.withAlt (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (h : Between H S base start E mine k m s L) (keep : H.Keeps rs m heap)
    (inside : ∀ r ∈ rs, r ∈ spots E.sp os ∨ ∃ b ∈ L.altBlocks ++ mine, Part r b)
    (gap : ∀ o ∈ os, ∀ z ∈ sideSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520)
    (new : StackVector heap (E.sp + 336#64) out cap rows) (even : out.toNat % 8 = 0)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520) (items : stackItems rows = stack)
    (work : HeapWork H S base heap (L.blocks ++ (stackBlocks out cap rows ++ mine')) j)
    (trail : ∃ news, HeapTrail H E.ranges start heap news ∧
      ∀ b ∈ L.blocks ++ stackBlocks out cap rows, b ∈ news) :
    Between H S base start E mine' j heap { s with altStack := stack }
      { L with altOut := out, altCap := cap, altRows := rows } := by
  have stage := h.stage
  have side {b : Word × Nat} (mem : b ∈ L.altBlocks ++ mine) :
      b ∈ L.blocks ++ (L.altBlocks ++ mine) := List.mem_append_right _ mem
  have main {b : Word × Nat} (mem : b ∈ L.blocks) : b ∈ L.blocks ++ (L.altBlocks ++ mine) :=
    List.mem_append_left _ mem
  have inner := E.slots fit
  have shared {q : Word × Nat} (part : Part q S)
      (far : ∀ r ∈ spots E.sp os, Apart r q) : ∀ r ∈ rs, Apart r q := by
    intro r mem
    rcases inside r mem with mem | ⟨b, mem', sub⟩
    · exact far r mem
    · exact ((stage.work.away b (side mem')).mono sub).mono_right part
  have slot (o : Word) (n : Nat) (own : (o, n) ∈ sideSlots)
      (inStack : (o + 65776#64).toNat + n ≤ 67520) : ∀ r ∈ rs, Apart r (E.sp + o, n) :=
    shared (fixed.frame.slot o n inStack) fun r mem =>
      spots_apart gap r mem _ (List.mem_map.mpr ⟨(o, n), own, rfl⟩)
  have vec : ∀ r ∈ rs, Apart r (E.vec, 24) :=
    shared fixed.inside fun r mem => fixed.apart.mono (inner r mem)
  have away (r : Word × Nat) (mem : r ∈ rs) (b : Word × Nat) (mem' : b ∈ L.blocks) :
      Apart r b := by
    rcases inside r mem with mem | ⟨q, own, sub⟩
    · exact ((stage.work.away b (main mem')).mono_right
        ((inner r mem).trans fixed.frame.inside)).symm
    · exact ((List.pairwise_append.mp stage.work.apart).2.2 b mem' q own).symm.mono sub
  have owned (o : Word) (n : Nat) (fits : (o + 65776#64).toNat + n ≤ 67520) :
      H.Owned m (E.sp + o) n :=
    stage.work.owned (r := (E.sp + o, n)) ⟨S, List.mem_cons_self, fixed.frame.slot o n fits⟩
  have own (b : Word × Nat) (mem : b ∈ L.blocks) : H.Owned m b.1 b.2 :=
    Heap.block_owned (stage.work.live b (main mem))
  have sideFit : ∀ o ∈ sideSlots, (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by decide
  have cells : Cells heap E.sp (E.during { s with altStack := stack }
      { L with altOut := out, altCap := cap, altRows := rows }).cells := by
    refine alt_cells (P := fun v => readLE heap (E.sp + v.1) v.2.1 = v.2.2) (L := L)
      (fun v mem slotted => ?_) new.first ?_ ?_
    · obtain ⟨z, listed, fits⟩ := slotted
      have part : Part (E.sp + v.1, v.2.1) (E.sp + z.1, z.2) := .offsets fits
      refine (keep.read ?_ (Clear.apart (r := (E.sp + v.1, v.2.1)) fun r mem' =>
        (slot z.1 z.2 listed (sideFit z listed) r mem').mono_right part)).trans (stage.cells v mem)
      exact stage.work.owned (r := (E.sp + v.1, v.2.1)) ⟨S, List.mem_cons_self,
        part.trans (fixed.frame.slot z.1 z.2 (sideFit z listed))⟩
    · have := new.last
      rwa [BitVec.add_assoc] at this
    · have := new.stop
      rwa [BitVec.add_assoc] at this
  have count : readLE heap (E.sp + 72#64) 8 = word s.opCount :=
    (keep.read (owned 72#64 8 (by decide)) (Clear.apart (r := (E.sp + 72#64, 8))
      (slot 72#64 8 (by decide) (by decide)))).trans stage.count
  obtain ⟨news, after, listed⟩ := trail
  refine ⟨⟨cells, count,
      stage.payload.keeps keep (owned 312#64 24 (by decide))
        (fun b mem => own b (List.mem_append_left _ mem)) (slot 312#64 24 (by decide) (by decide))
        fun r mem b mem' => away r mem b (List.mem_append_left _ mem'),
      stage.stack.keeps keep (stage.work.owned (r := (E.vec, 24))
          ⟨S, List.mem_cons_self, fixed.inside⟩)
        (fun b mem => own b (List.mem_append_right _ (List.mem_append_left _ mem))) vec
        (fun r mem b mem' => away r mem b (List.mem_append_right _ (List.mem_append_left _ mem'))),
      stage.even, stage.short, work, news, after,
      fun b mem => listed b (List.mem_append_left _ mem)⟩,
    new, even, short, ⟨news, after, listed⟩, h.items, items, h.within, fun tap => ?_⟩
  have size : E.execSize = 121 := ite_eq_left tap
  have place := exec.inside
  have far := shared exec.inside fun r mem => exec.apart.mono (inner r mem)
  rw [size] at place far
  exact ((h.held tap).keeps keep
    (stage.work.owned (r := (E.exec, 121)) ⟨S, List.mem_cons_self, place⟩) far).move
      (fun _ _ => rfl) rfl rfl

/-- Stores to slots that hold no part of the state keep it. -/
theorem Between.quiet (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (h : Between H S base start E mine k m s L) (keep : Changes (spots E.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ (336#64, 24) :: sideSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520) :
    Between H S base start E mine k heap s L := by
  have owned := fixed.frame.owned h.stage.work fit
  have keeps := Heap.Keeps.changes keep owned
  obtain ⟨news, trail, listed⟩ := h.trail
  have side (b : Word × Nat) (mem : b ∈ L.altBlocks) : b ∈ L.blocks ++ (L.altBlocks ++ mine) :=
    List.mem_append_right _ (List.mem_append_left _ mem)
  have inner := E.slots fit
  have alt : StackVector heap (E.sp + 336#64) L.altOut L.altCap L.altRows :=
    h.alt.keeps keeps (h.stage.work.owned (r := (E.sp + 336#64, 24))
        ⟨S, List.mem_cons_self, fixed.frame.slot 336#64 24 (by decide)⟩)
      (fun b mem => Heap.block_owned (h.stage.work.live b (side b mem)))
      (fun r mem => spots_apart (fun o own z mem' => gap o own z mem') r mem _
        (List.mem_map.mpr ⟨(336#64, 24), List.mem_cons_self, rfl⟩))
      fun r mem b mem' => ((h.stage.work.away b (side b mem')).mono_right
        ((inner r mem).trans fixed.frame.inside)).symm
  exact h.withAlt fixed exec keeps (fun r mem => .inl mem)
    (fun o mem z mem' => gap o mem z (List.mem_cons_of_mem _ mem')) fit alt h.altEven h.altShort
    h.altItems
    (fixed.frame.changes h.stage.work keep fit)
    ⟨news, trail.next keeps fun q mem => ⟨E.range, by simp [EvalCall.ranges], inner q mem⟩, listed⟩

end BtcLean.Impl.ISA.RV64.CoreEval
