import BtcLean.Impl.ISA.RV64.CoreEvalFullEnter

/-!
  # The copy in the push function on RV64

  Contents of more than one byte are copied by a call to memmove. The last
  instructions before the epilogue store the end of the contents and the
  new end of the stack.

  Checked claims:
  * `pushHead`: the new header names the block, and the copy starts.
  * `pushTail`: after the copy the stack has one more header.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {cell vec sp place item ptr b : Word}
  {r g : Nat → Word} {len : Nat}

/-- The header gets the block, and memmove is called. -/
theorem pushHead (helpers : StackHelpers p m) (hold : Regs (pushLive g sp place vec cell item) r)
    (block : r 15 = b) (count : r 19 = word len) (many : 1 < len) (short : len ≤ 520)
    (write : Span p.writable place 24) (levelPlace : place.toNat % 8 = 0)
    (source : Span p.readable item 24) (levelItem : item.toNat % 8 = 0)
    (gap : Apart (place, 24) (item, 24))
    (begin_ : readLE m item 8 = ptr) (sourceEnd : readLE m (item + 8#64) 8 = ptr + word len) :
    CheckedArrives p ⟨coreRV64StackPushBase + 92, r, m⟩ (fun t =>
      t.mem = storeLE 8 (storeLE 8 (storeLE 8 m place b) (place + 8#64) b) (place + 16#64)
        (b + word len) ∧
      Regs (pushLive g sp place vec cell item) t.regs ∧ t.regs 19 = word len ∧
      t.pc = HeapService.move.base ∧ t.regs 1 = coreRV64StackPushBase + 132 ∧ t.regs 10 = b ∧
      t.regs 11 = ptr ∧ t.regs 12 = word len) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r22, r26, r27⟩ := pushLive_all hold
  have w8 := field_access write levelPlace 8#64 8 (by decide) (by decide)
  have w16 := field_access write levelPlace 16#64 8 (by decide) (by decide)
  have w0 := first_access write levelPlace 8 (by decide) (by decide)
  have s8 := field_access source levelItem 8#64 8 (by decide) (by decide)
  have s0 := first_access source levelItem 8 (by decide) (by decide)
  rv_steps 3 linked ex w0 [r8, r9, r22, block, count, BitVec.add_comm (word len) b]
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m place b)
      (place + 8#64) b) (place + 16#64) (b + word len)) := by rv_fields
  generalize storeLE 8 _ (place + 16#64) _ = heap at *
  have clear : Clear [(place, 24)] item 24 :=
    Clear.apart (r := (item, 24)) (List.forall_mem_singleton.mpr gap)
  have i0 : readLE heap item 8 = ptr :=
    (built.read (by simpa using clear.field 0 8 (by decide))).trans begin_
  have i8 : readLE heap (item + 8#64) 8 = ptr + word len :=
    (built.read (clear.field 8 8 (by decide))).trans sourceEnd
  rv_steps 2 linked ex w0 [r8, r9, r22, block, i0, i8, X86.Counts.distance,
    signedUpTo (n := len) (k := 1) (by omega) (by decide), show ¬len ≤ 1 by omega]
  refine ⟨_, .refl, rfl, ?_, rfl, by dsimp only [HeapService.base]; decide, rfl, rfl, rfl, rfl⟩
  simp [Regs, pushLive, put_apply, *]

/-- The end of the contents and the end of the stack are stored. -/
theorem pushTail (helpers : StackHelpers p m) (hold : Regs (pushLive g sp place vec cell item) r)
    (result : r 10 = b) (count : r 19 = word len)
    (read : Span p.readable vec 24) (writeVec : Span p.writable vec 24)
    (level : vec.toNat % 8 = 0) (last : readLE m (vec + 8#64) 8 = place)
    (write : Span p.writable place 24) (levelPlace : place.toNat % 8 = 0) :
    CheckedArrives p ⟨coreRV64StackPushBase + 132, r, m⟩ (fun t =>
      t.mem = storeLE 8 (storeLE 8 m (place + 8#64) (b + word len)) (vec + 8#64) (place + 24#64) ∧
      Regs (pushLive g sp place vec cell item) t.regs ∧ t.pc = coreRV64StackPushBase + 144) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r22, r26, r27⟩ := pushLive_all hold
  have v8 := field_access read level 8#64 8 (by decide) (by decide)
  have x8 := field_access writeVec level 8#64 8 (by decide) (by decide)
  have w8 := field_access write levelPlace 8#64 8 (by decide) (by decide)
  rv_steps 2 linked ex v8 [r8, r9, result, count, last] 144
  refine ⟨_, .refl, rfl, ?_, rfl⟩
  simp [Regs, pushLive, put_apply, *]

end BtcLean.Impl.ISA.RV64.CoreEval
