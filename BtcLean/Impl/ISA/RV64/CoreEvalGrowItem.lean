import BtcLean.Impl.ISA.RV64.CoreEvalGrowCode

/-!
  # The new element of a growing script stack on RV64

  The new element is a copy of the caller's vector. Its header goes behind
  the place of the old headers. An empty vector gets no block of its own.

  Checked claims:
  * The request has the size of the contents.
  * The header of an empty element has three null pointers.
  * The start and the end of the block are in the header before the copy.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp vec out item cell array place ptr a : Word} {n len : Nat}

/-- The local variables survive changes of other registers. -/
theorem GrowHold.keep {t : Nat → Word} (h : GrowHold sp vec out cell n g r)
    (same : ∀ j ∈ [2, 3, 4, 8, 9, 18, 19, 21, 22, 27], t j = r j) :
    GrowHold sp vec out cell n g t :=
  fun v mem => (same v.1 (List.mem_map_of_mem (f := Prod.fst) mem)).trans (h v mem)

/-- Show that a chain of stores to the fields of one object changes only that
object. -/
macro (name := rvFields) "rv_fields" : tactic => `(tactic| (
  try dsimp only
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine X86.StackReads.field ?_ _ (by decide)
    | with_reducible refine X86.StackReads.fieldTop ?_ (by decide)))

/-- After the first request the size of the contents is computed. -/
theorem growItem (linked : Linked p m) (hold : GrowHold sp vec out cell n g r)
    (r23 : r 23 = word (24 * n)) (r24 : r 24 = item) (block : r 10 = array)
    (at_ : word (24 * n) + array = place)
    (write : Span p.writable place 24) (even : place.toNat % 8 = 0)
    (access : Span p.readable item 24) (evenItem : item.toNat % 8 = 0)
    (first : readLE m item 8 = ptr) (last : readLE m (item + 8#64) 8 = ptr + word len)
    (small : len ≤ 520) :
    CheckedArrives p ⟨growEntry + 446, r, m⟩ (fun t =>
      GrowHold sp vec out cell n g t.regs ∧ t.regs 20 = array ∧ t.regs 23 = place ∧
      Changes [(place, 24)] m t.mem ∧
      if len = 0 then t.pc = growEntry + 196 ∧ t.regs 24 = 0 ∧ t.regs 25 = 0 ∧
        readLE t.mem place 8 = 0 ∧ readLE t.mem (place + 16#64) 8 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = growEntry + 152 ∧ t.regs 24 = item ∧
        t.regs 26 = word len ∧ t.regs 10 = word len) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  have i8 := field_access access evenItem 8#64 8 (by decide) (by decide)
  have i0 := first_access access evenItem 8 (by decide) (by decide)
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  have regs := hold.all
  have value := X86.Counts.value (n := len) (by omega)
  rv_steps 5 linked ex w0 [r23, r24, block, first, last, at_] 108
  by_cases none : len = 0
  · subst none
    have zero : ptr + word 0 = ptr := BitVec.add_zero ptr
    rv_norm [zero, beq_self_eq_true]
    rv_steps 3 linked ex w0 [r23, r24, block, first, last, at_] 196
    exact ⟨_, .refl, hold.keep (by simp [put_apply]), rfl, rfl, by rv_fields, rfl, rfl, rfl,
      by rv_norm [at_], by rv_norm [at_]⟩
  · have plus := signedMinus (n := len) (by omega)
    have differ := X86.Counts.differ ptr (n := len) (by omega) (by omega)
    rv_norm [differ]
    rv_steps 2 linked ex w0 [r23, r24, block, first, last, at_, X86.Counts.span,
      X86.Counts.distance, plus, none]
    exact ⟨_, .refl, hold.keep (by simp [put_apply]), rfl, rfl, by rv_fields,
      by dsimp only [HeapService.base]; decide, rfl, r24, rfl, rfl⟩

/-- The header receives the block, and the copy starts. A single byte is
copied without a call. -/
theorem growPlace (linked : Linked p m) (hold : GrowHold sp vec out cell n g r)
    (r20 : r 20 = array) (r23 : r 23 = place) (r24 : r 24 = item) (r26 : r 26 = word len)
    (block : r 10 = a)
    (write : Span p.writable place 24) (even : place.toNat % 8 = 0)
    (access : Span p.readable item 24) (evenItem : item.toNat % 8 = 0)
    (first : readLE m item 8 = ptr) (last : readLE m (item + 8#64) 8 = ptr + word len)
    (pos : 0 < len) (small : len ≤ 520) (from_ : DataAccess p.readable ptr 1)
    (into : DataAccess p.writable a 1) :
    CheckedArrives p ⟨growEntry + 152, r, m⟩ (fun t => ∃ heap,
      GrowHold sp vec out cell n g t.regs ∧ t.regs 20 = array ∧ t.regs 23 = place ∧
      t.regs 24 = a ∧ t.regs 25 = word len ∧
      Changes [(place, 24)] m heap ∧ readLE heap place 8 = a ∧
      readLE heap (place + 16#64) 8 = a + word len ∧
      if len = 1 then t.pc = growEntry + 196 ∧ t.mem = storeLE 1 heap a (readLE heap ptr 1)
      else t.pc = (HeapService.move).base ∧ t.regs 1 = growEntry + 196 ∧ t.mem = heap ∧
        t.regs 10 = a ∧ t.regs 11 = ptr ∧ t.regs 12 = word len) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  have i8 := field_access access evenItem 8#64 8 (by decide) (by decide)
  have i0 := first_access access evenItem 8 (by decide) (by decide)
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  rv_steps 4 linked ex w0 [r23, r24, r26, block, first, last, X86.Counts.span,
    X86.Counts.distance, signedUpTo (n := len) (k := 1) (by omega) (by decide)]
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m place a)
      (place + 8#64) a) (place + 16#64) (word len + a)) := by rv_fields
  have one : readLE (storeLE 8 (storeLE 8 (storeLE 8 m place a) (place + 8#64) a) (place + 16#64)
      (word len + a)) place 8 = a := by rv_norm [r20]
  have two : readLE (storeLE 8 (storeLE 8 (storeLE 8 m place a) (place + 8#64) a) (place + 16#64)
      (word len + a)) (place + 16#64) 8 = a + word len := by
    rv_norm [r20]
    exact BitVec.add_comm _ _
  by_cases single : len = 1
  · subst single
    rv_norm [le_refl]
    rv_steps 3 linked ex w0 [r23, r24, show word 1 = 1#64 from rfl, beq_self_eq_true, bne, block]
      196
    exact ⟨_, .refl, _, hold.keep (by simp [put_apply]), r20, r23, rfl, rfl, built, one, two, rfl,
      rfl⟩
  · rv_norm [show ¬len ≤ 1 by omega]
    rv_steps 1 linked ex w0 [r23, r24, block]
    simp only [single, ↓reduceIte]
    exact ⟨_, .refl, _, hold.keep (by simp [put_apply]), r20, r23, rfl, rfl, built, one, two,
      by dsimp only [HeapService.base]; decide, rfl, rfl, block, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
