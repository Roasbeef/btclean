import BtcLean.Impl.ISA.X86.InterpreterBetween
import BtcLean.Impl.ISA.X86.InterpreterExecData

/-!
  # New values of the local variables on x86-64

  The loop and a few opcodes store to local variables: the opcode count, the
  position, the two words for the conditionals and the last code separator.
  Such a store leads from the state for one reference state to the state for
  another one.

  Checked claims:
  * `Between.frame`: after stores to these variables and to the execution
    data the state is in place for any reference state with the same stacks
    whose variables have the stored values.
  * `Between.vars`: stores to the variables alone keep the execution data.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (separatorByte)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ExecState)
open StackBlock (spots)

/-- The slots of the frame that these stores leave alone. -/
def stillSlots : List (Word × Nat) :=
  [(66#64, 2), (68#64, 4), (72#64, 16), (104#64, 4), (120#64, 48), (168#64, 4), (320#64, 24),
    (1784#64, 8), (1800#64, 56), (184#64, 8), (288#64, 24)]

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs : Word} {E : EvalCall}
  {mine os qs : List (Word × Nat)} {k : Nat} {s s' : ExecState} {L : Layout}

/-- Four variables depend on the reference state. The others are the same
for both states. -/
private theorem during_cells {P : Word × Nat × Word → Prop}
    (still : ∀ v ∈ (E.during s L).cells, (∃ z ∈ stillSlots, (v.1 - z.1).toNat + v.2.1 ≤ z.2) → P v)
    (separator : P (88#64, 8, (E.during s' L).codeStart))
    (depth : P (96#64, 4, (E.during s' L).depth))
    (position : P (108#64, 4, word s'.opcodePosition))
    (closed : P (112#64, 4, (E.during s' L).closed)) : ∀ v ∈ (E.during s' L).cells, P v := by
  have old (v : Word × Nat × Word) (mem : v ∈ (E.during s L).cells)
      (slot : ∃ z ∈ stillSlots, (v.1 - z.1).toNat + v.2.1 ≤ z.2) : P v := still v mem slot
  simp only [EvalCall.cells, List.forall_mem_cons] at old ⊢
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, -, -, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, -⟩ := old
  exact ⟨h1 (by decide), h2 (by decide), h3 (by decide), h4 (by decide), h5 (by decide), separator,
    depth, h8 (by decide), position, closed, h11 (by decide), h12 (by decide), h13 (by decide),
    h14 (by decide), h15 (by decide), h16 (by decide), h17 (by decide), h18 (by decide),
    h19 (by decide), h20 (by decide), h21 (by decide), h22 (by decide), h23 (by decide),
    h24 (by decide), h25 (by decide), h26 (by decide), h27 (by decide), h28 (by decide),
    h29 (by decide), by simp⟩

/-- Stores to the variables of the loop lead to the state for `s'`. -/
theorem Between.frame (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine k m s L)
    (keep : Changes (spots E.sp os ++ qs) m heap)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (gap : ∀ o ∈ os, ∀ z ∈ stillSlots, SlotsApart o z)
    (other : ∀ q ∈ qs, Part q (E.exec, E.execSize))
    (separator : readLE heap (E.sp + 88#64) 8 = (E.during s' L).codeStart)
    (depth : readLE heap (E.sp + 96#64) 4 = (E.during s' L).depth)
    (count : readLE heap (E.sp + 100#64) 4 = word s'.opCount)
    (position : readLE heap (E.sp + 108#64) 4 = word s'.opcodePosition)
    (closed : readLE heap (E.sp + 112#64) 4 = (E.during s' L).closed)
    (items : s'.stack = s.stack) (altItems : s'.altStack = s.altStack)
    (within : separatorByte s' ≤ E.code.length)
    (held : E.version = 3#64 → ExecHeld start heap E.exec E.single s') :
    Between H S base start E mine k heap s' L := by
  have stage := h.stage
  have inner := E.slots fit
  have inside : ∀ r ∈ spots E.sp os ++ qs, Part r S := fun r mem =>
    (List.mem_append.mp mem).elim (fun mem => (inner r mem).trans fixed.frame.inside)
      fun mem => (other r mem).trans exec.inside
  have bound : ∀ r ∈ spots E.sp os ++ qs, ∃ q ∈ E.ranges, Part r q := fun r mem =>
    (List.mem_append.mp mem).elim (fun mem => ⟨E.range, by simp [EvalCall.ranges], inner r mem⟩)
      fun mem => ⟨(E.exec, E.execSize), by simp [EvalCall.ranges, exec.listed], other r mem⟩
  have vec : ∀ r ∈ spots E.sp os ++ qs, Apart r (E.vec, 24) := fun r mem =>
    (List.mem_append.mp mem).elim (fun mem => fixed.apart.mono (inner r mem))
      fun mem => exec.vec.mono (other r mem)
  have still : ∀ r ∈ spots E.sp os ++ qs, ∀ z ∈ spots E.sp stillSlots, Apart r z := by
    intro r mem z mem'
    rcases List.mem_append.mp mem with mem | mem
    · exact spots_apart gap r mem z mem'
    · refine (exec.apart.symm.mono (other r mem)).mono_right ?_
      exact E.slots (by decide) z mem'
  have slot (o : Word) (n : Nat) (own : (o, n) ∈ stillSlots) :
      ∀ r ∈ spots E.sp os ++ qs, Apart r (E.sp + o, n) := fun r mem =>
    still r mem _ (List.mem_map.mpr ⟨(o, n), own, rfl⟩)
  have owned : ∀ r ∈ spots E.sp os ++ qs, H.Owned m r.1 r.2 := fun r mem =>
    stage.work.owned ⟨S, List.mem_cons_self, inside r mem⟩
  have keeps := Heap.Keeps.changes keep owned
  have work := stage.work.changes keep fun r mem => ⟨S, List.mem_cons_self, inside r mem⟩
  have own (b : Word × Nat) (mem : b ∈ L.blocks ++ (L.altBlocks ++ mine)) :
      H.Owned m b.1 b.2 := Heap.block_owned (stage.work.live b mem)
  have away (r : Word × Nat) (mem : r ∈ spots E.sp os ++ qs) (b : Word × Nat)
      (mem' : b ∈ L.blocks ++ (L.altBlocks ++ mine)) : Apart r b :=
    ((stage.work.away b mem').mono_right (inside r mem)).symm
  have inStack (o : Word) (n : Nat) (fits : (o + 65760#64).toNat + n ≤ 67616) :
      H.Owned m (E.sp + o) n :=
    stage.work.owned (r := (E.sp + o, n)) ⟨S, List.mem_cons_self, fixed.frame.slot o n fits⟩
  have main {b : Word × Nat} (mem : b ∈ L.blocks) : b ∈ L.blocks ++ (L.altBlocks ++ mine) :=
    List.mem_append_left _ mem
  have side {b : Word × Nat} (mem : b ∈ L.altBlocks) : b ∈ L.blocks ++ (L.altBlocks ++ mine) :=
    List.mem_append_right _ (List.mem_append_left _ mem)
  have cells : Cells heap E.sp (E.during s' L).cells := by
    refine during_cells (P := fun v => readLE heap (E.sp + v.1) v.2.1 = v.2.2) (s := s)
      (fun v mem slotted => ?_) separator depth position closed
    obtain ⟨z, own, fits⟩ := slotted
    refine (keep.read (Clear.apart (r := (E.sp + v.1, v.2.1)) fun r mem' => ?_)).trans
      (stage.cells v mem)
    exact (slot z.1 z.2 own r mem').mono_right (.offsets fits)
  obtain ⟨news, trail, listed⟩ := h.trail
  have trail' := trail.next keeps fun q mem =>
    (bound q mem).imp fun r part => ⟨List.mem_append_left _ part.1, part.2⟩
  refine ⟨⟨cells, count,
      stage.payload.keeps keeps (inStack 288#64 24 (by decide))
        (fun b mem => own b (main (List.mem_append_left _ mem))) (slot 288#64 24 (by decide))
        fun r mem b mem' => away r mem b (main (List.mem_append_left _ mem')),
      stage.stack.keeps keeps (stage.work.owned (r := (E.vec, 24))
          ⟨S, List.mem_cons_self, fixed.inside⟩)
        (fun b mem => own b (main (List.mem_append_right _ (List.mem_append_left _ mem)))) vec
        (fun r mem b mem' => away r mem b
          (main (List.mem_append_right _ (List.mem_append_left _ mem')))),
      stage.short, work, news, trail', fun b mem => listed b (List.mem_append_left _ mem)⟩,
    h.alt.keeps keeps (inStack 320#64 24 (by decide)) (fun b mem => own b (side mem))
      (slot 320#64 24 (by decide)) (fun r mem b mem' => away r mem b (side mem')),
    h.altShort, ⟨news, trail', listed⟩, h.items.trans items.symm, h.altItems.trans altItems.symm,
    within, held⟩

/-- Stores to the variables of the loop alone. The new state has the same
separator and the same signature budget. -/
theorem Between.vars (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine k m s L)
    (keep : Changes (spots E.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (gap : ∀ o ∈ os, ∀ z ∈ stillSlots, SlotsApart o z)
    (separator : readLE heap (E.sp + 88#64) 8 = (E.during s' L).codeStart)
    (depth : readLE heap (E.sp + 96#64) 4 = (E.during s' L).depth)
    (count : readLE heap (E.sp + 100#64) 4 = word s'.opCount)
    (position : readLE heap (E.sp + 108#64) 4 = word s'.opcodePosition)
    (closed : readLE heap (E.sp + 112#64) 4 = (E.during s' L).closed)
    (items : s'.stack = s.stack) (altItems : s'.altStack = s.altStack)
    (same : s'.codeSeparator = s.codeSeparator)
    (weight : s'.validationWeight = s.validationWeight) :
    Between H S base start E mine k heap s' L := by
  refine h.frame (qs := []) fixed exec (by rwa [List.append_nil]) fit gap (by simp) separator depth
    count position closed items altItems ?_ fun tap => ?_
  · rw [separatorByte, same]
    exact h.within
  · have size : E.execSize = 121 := ite_eq_left tap
    refine (h.held tap).move (fun x hit => keep x (outside_iff.mpr fun r mem own => ?_)) ?_ weight
    · exact exec.apart x (E.slots fit r mem x own) (size ▸ hit)
    · rw [Script.Interpreter.codeSeparatorPosition, same]
      rfl

end BtcLean.Impl.ISA.X86.Interpreter
