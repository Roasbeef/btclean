import BtcLean.Impl.ISA.X86.InterpreterResume

/-!
  # Changes of the alternative stack on x86-64

  OP_TOALTSTACK and OP_FROMALTSTACK change the header of the alternative
  stack in the frame and the blocks behind it. The payload, the main stack
  and the other local variables stay as they are.

  Checked claims:
  * `Between.withAlt`: after such a change the state is in place with the new
    alternative stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ExecState)
open StackBlock (spots)

/-- The slots of the state without the header of the alternative stack. -/
def sideSlots : List (Word × Nat) :=
  [(66#64, 2), (68#64, 4), (72#64, 24), (96#64, 4), (104#64, 12), (120#64, 48), (168#64, 4),
    (1784#64, 8), (1800#64, 56), (100#64, 4), (288#64, 24), (184#64, 8)]

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs out : Word} {E : EvalCall}
  {mine mine' rs os : List (Word × Nat)} {k j cap : Nat} {rows : List StackRow} {s : ExecState}
  {L : Layout} {stack : List (List UInt8)}

/-- Three variables belong to the alternative stack. The others are the same
for both states. -/
private theorem alt_cells {P : Word × Nat × Word → Prop} {M : Layout}
    (still : ∀ v ∈ (E.during s L).cells, (∃ z ∈ sideSlots, (v.1 - z.1).toNat + v.2.1 ≤ z.2) → P v)
    (first : P (320#64, 8, M.altOut))
    (last : P (328#64, 8, M.altOut + word (24 * M.altRows.length)))
    (stop : P (336#64, 8, M.altOut + word (24 * M.altCap))) :
    ∀ v ∈ (E.during { s with altStack := stack } M).cells, P v := by
  simp only [EvalCall.cells, List.forall_mem_cons] at still ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, -, -, -,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, -⟩ := still
  exact ⟨h1 (by decide), h2 (by decide), h3 (by decide), h4 (by decide), h5 (by decide),
    h6 (by decide), h7 (by decide), h8 (by decide), h9 (by decide), h10 (by decide),
    h11 (by decide), h12 (by decide), h13 (by decide), h14 (by decide), h15 (by decide),
    h16 (by decide), h17 (by decide), first, last, stop, h21 (by decide), h22 (by decide),
    h23 (by decide), h24 (by decide), h25 (by decide), h26 (by decide), h27 (by decide),
    h28 (by decide), h29 (by decide), by simp⟩

/-- Steps that only change the alternative stack lead to the state with the
new one. They may also use the blocks `mine`. -/
theorem Between.withAlt (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine k m s L) (keep : H.Keeps rs m heap)
    (inside : ∀ r ∈ rs, r ∈ spots E.sp os ∨ ∃ b ∈ L.altBlocks ++ mine, Part r b)
    (gap : ∀ o ∈ os, ∀ z ∈ sideSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (new : StackVector heap (E.sp + 320#64) out cap rows)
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
      (inStack : (o + 65760#64).toNat + n ≤ 67616) : ∀ r ∈ rs, Apart r (E.sp + o, n) :=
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
  have owned (o : Word) (n : Nat) (fits : (o + 65760#64).toNat + n ≤ 67616) :
      H.Owned m (E.sp + o) n :=
    stage.work.owned (r := (E.sp + o, n)) ⟨S, List.mem_cons_self, fixed.frame.slot o n fits⟩
  have own (b : Word × Nat) (mem : b ∈ L.blocks) : H.Owned m b.1 b.2 :=
    Heap.block_owned (stage.work.live b (main mem))
  have sideFit : ∀ o ∈ sideSlots, (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by decide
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
  have count : readLE heap (E.sp + 100#64) 4 = word s.opCount :=
    (keep.read (owned 100#64 4 (by decide)) (Clear.apart (r := (E.sp + 100#64, 4))
      (slot 100#64 4 (by decide) (by decide)))).trans stage.count
  obtain ⟨news, after, listed⟩ := trail
  refine ⟨⟨cells, count,
      stage.payload.keeps keep (owned 288#64 24 (by decide))
        (fun b mem => own b (List.mem_append_left _ mem)) (slot 288#64 24 (by decide) (by decide))
        fun r mem b mem' => away r mem b (List.mem_append_left _ mem'),
      stage.stack.keeps keep (stage.work.owned (r := (E.vec, 24))
          ⟨S, List.mem_cons_self, fixed.inside⟩)
        (fun b mem => own b (List.mem_append_right _ (List.mem_append_left _ mem))) vec
        (fun r mem b mem' => away r mem b (List.mem_append_right _ (List.mem_append_left _ mem'))),
      stage.short, work, news, after, fun b mem => listed b (List.mem_append_left _ mem)⟩,
    new, short, ⟨news, after, listed⟩, h.items, items, h.within, fun tap => ?_⟩
  have size : E.execSize = 121 := ite_eq_left tap
  have place := exec.inside
  have far := shared exec.inside fun r mem => exec.apart.mono (inner r mem)
  rw [size] at place far
  exact ((h.held tap).keeps keep
    (stage.work.owned (r := (E.exec, 121)) ⟨S, List.mem_cons_self, place⟩) far).move
      (fun _ _ => rfl) rfl rfl

end BtcLean.Impl.ISA.X86.Interpreter
