import BtcLean.Impl.ISA.X86.InterpreterGrowEnter

/-!
  # The new element of a growing stack on x86-64

  The new element is a copy of the caller's vector. Its header goes behind
  the place of the old headers. An empty vector gets no block of its own.

  Checked claims:
  * The request has the size of the contents.
  * The header of an empty element has three null pointers.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs vec out item slot array place ptr : Word} {n len : Nat}

/-- The ranges written while the header of the new element is built. -/
def itemRanges (sp place : Word) : List (Word × Nat) :=
  (place, 24) :: spots sp [(18446744073709551608#64, 8), (24#64, 8)]

/-- After the first request the size of the contents is computed. -/
theorem growItem (linked : Linked p m) (room : StackRoom p 4104 112 0 sp) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = growing out vec (word (24 * n)) slot n j) (block : r 0 = array)
    (at_ : word (24 * n) + array = place) (src : readLE m (sp + 8#64) 8 = item)
    (write : UserSpan p.writable place 24)
    (away : DisjointRead (sp - BitVec.ofNat 64 4104) 4216 place 24)
    (access : UserSpan p.readable item 16)
    (gap : DisjointRead place 24 item 16)
    (first : readLE m item 8 = ptr) (last : readLE m (item + 8#64) 8 = ptr + word len)
    (small : len ≤ 520) :
    CheckedArrives p ⟨growEntry + 540, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (itemRanges sp place) m t.mem ∧
      if len = 0 then t.pc = growEntry + 280 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = growing out vec place array n j) ∧
        t.regs 1 = 0 ∧ t.regs 2 = 0 ∧ readLE t.mem place 8 = 0 ∧ readLE t.mem (place + 16#64) 8 = 0
      else Calling sp fs (growing out vec place array n) heap (HeapService.new).base
          (growEntry + 206) t ∧
        t.regs 7 = word len ∧ readLE t.mem (sp + 24#64) 8 = word len) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  have i8 : UserSpan p.readable (item + 8#64) 8 := access.field 8 8 (by decide)
  have i0 : UserSpan p.readable item 8 := by simpa using access.field 0 8 (by decide)
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have g0 : DisjointRead (place + 16#64) 8 item 8 := by
    simpa using (gap.storeField 16 8 (by decide)).field 0 8 (by decide)
  have g8 : DisjointRead (place + 16#64) 8 (item + 8#64) 8 :=
    (gap.storeField 16 8 (by decide)).field 8 8 (by decide)
  have at16 : word (24 * n) + (array + 16#64) = place + 16#64 := by rw [← BitVec.add_assoc, at_]
  have at8 : word (24 * n) + (array + 8#64) = place + 8#64 := by rw [← BitVec.add_assoc, at_]
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := kept
  simp only [growing] at r3 r5 r12 r13 r14 r15
  x86_walk linked ex room [top, block, r14, src, first, last, at_, at16, at8, g0.read_store,
    g8.read_store, Counts.span, Counts.distance] 148 280
  have changed (heap : Memory) (v w z : Word) (h : Changes (itemRanges sp place) m heap) :
      Changes (itemRanges sp place) m (storeLE 8 (storeLE 8 (storeLE 8 heap (place + 16#64) v)
        place w) (place + 8#64) z) := by
    have own : (place, 24) ∈ itemRanges sp place := List.mem_cons_self
    exact ((h.trans (.store own (off := 16) (by decide) rfl _ _)).trans
      (.store own (off := 0) (by decide) (by simp) _ _)).trans
      (.store own (off := 8) (by decide) rfl _ _)
  have spill (heap : Memory) (o v : Word) (own : (o, 8) ∈ [((18446744073709551608#64 : Word), 8),
      (24#64, 8)]) (h : Changes (itemRanges sp place) m heap) :
      Changes (itemRanges sp place) m (storeLE 8 heap (sp + o) v) :=
    h.trans (.store (off := 0) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, own, rfl⟩))
      le_rfl (by simp) _ _)
  by_cases none : len = 0
  · subst none
    simp only [word, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
    x86_steps 2 linked ex room [top] 280
    have low : DisjointRead (place + 16#64) 8 place 8 := by
      simpa using DisjointRead.atOffsets (dst := 16#64) (src := 0#64) (width := 8)
        (count := 8) place (by decide)
    have low8 : DisjointRead (place + 8#64) 8 place 8 := by
      simpa using DisjointRead.atOffsets (dst := 8#64) (src := 0#64) (width := 8)
        (count := 8) place (by decide)
    have far : DisjointRead (sp + 24#64) 8 place 8 := by
      have := (away.storeField 4128 8 (by decide)).field 0 8 (by decide)
      rw [BitVec.add_zero] at this
      rwa [show sp - BitVec.ofNat 64 4104 + BitVec.ofNat 64 4128 = sp + 24#64 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at this
    refine ⟨by dsimp only; decide, _, .refl, m, ?_, rfl, ?_, rfl, ?_, by simp [put_apply],
      by simp [put_apply], ?_, StackReads.eight _ _ _⟩
    · exact (spill _ _ _ (by simp) (changed _ _ _ _ .refl)).trans
        (.store List.mem_cons_self (off := 16) (by decide) rfl _ _)
    · simp [put_apply, top]
    · simp [calleeSaved, put_apply, growing, r3, r5, r12, r13]
    · rw [low.read_store, far.read_store, low8.read_store, StackReads.eight]
  · rw [Counts.differ ptr (by omega) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, none]
    have plus : decide ((word len).toInt < 0) = false := by
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega)]
      exact decide_eq_false (by omega)
    x86_walk linked ex room [top, Counts.span, Counts.distance, plus, Bool.false_eq_true,
      ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, ?_⟩
    · exact spill _ _ _ (by simp) (spill _ _ _ (by simp) (changed _ _ _ _ .refl))
    · dsimp only [HeapService.base]; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply, growing, r3, r5, r12, r13]
    · x86_norm [word]

end BtcLean.Impl.ISA.X86.Interpreter
