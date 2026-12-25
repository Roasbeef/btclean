import BtcLean.Impl.ISA.RV64.CoreEvalAppendCode
import BtcLean.Impl.ISA.RV64.CoreEvalBody

/-!
  # What the code that copies an element to the frame does on RV64

  The handlers first copy each element to a vector in the frame. The
  compiler put the copy constructor in line at each use. The uses differ only
  in registers, slots and addresses. `SaveCode` says what each part of such a
  use does.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

/-- A header that names a new block without contents. -/
def headed (m : Memory) (place b : Word) (len : Nat) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (place + 8#64) b) (place + 16#64) (b + word len)) place b

/-- The memory after the copy of at most one byte. -/
def copiedOne (m : Memory) (b ptr : Word) (len : Nat) : Memory :=
  if len = 1 then storeLE 1 m b (readLE m ptr 1) else m

/-- The code that copies the element with its header at `src` to the vector at
`slot` in the frame. The contents are `len` bytes at `ptr`. The two calls
return to `ask` and `copied`. A block of at most one byte is copied at
`small`. The values `one`, `two` and `tiny` are in registers over the first
call, over the second call and at `small`. In the end `Fin` holds. The code keeps the address
of the new block in the register `held`. -/
structure SaveCode (p : Permissions) (E : EvalCall) (out : Word) (count cap : Nat)
    (src slot ptr : Word) (len : Nat) (u : State) (ask copied small : Word)
    (one two : List (Nat × Word)) (tiny : Word → List (Nat × Word)) (Fin : State → Prop)
    (held : Nat := 15) : Prop where
  /-- The return addresses are even. -/
  even : ask.toNat % 2 = 0 ∧ copied.toNat % 2 = 0
  /-- The values are in callee-saved registers. -/
  kept : ∀ v ∈ one ++ two, v.1 ∈ saved
  /-- The header in the frame is cleared, and a block is requested. -/
  enter : Body p u.mem E out count cap → readLE u.mem src 8 = ptr →
    readLE u.mem (src + 8#64) 8 = ptr + word len → CheckedArrives p u fun t =>
      Changes [(E.sp + slot, 24)] u.mem t.mem ∧ EvalHold E t.regs ∧ Regs one t.regs ∧
      if len = 0 then t.pc = ask + 2#64 ∧ t.regs held = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = ask ∧ t.regs 10 = word len
  /-- The new block goes to the register `held`. -/
  taken : ∀ r m, Linked p m → CheckedArrives p ⟨ask, r, m⟩ fun t =>
    t = ⟨ask + 2#64, put r held (r 10), m⟩
  /-- The header names the block, and the size decides about the copy. -/
  hold : ∀ r m b, Body p m E out count cap → readLE m src 8 = ptr →
    readLE m (src + 8#64) 8 = ptr + word len → EvalHold E r → Regs one r → r held = b →
    CheckedArrives p ⟨ask + 2#64, r, m⟩ fun t =>
      t.mem = headed m (E.sp + slot) b len ∧ EvalHold E t.regs ∧
      if len ≤ 1 then t.pc = small ∧ Regs (tiny b) t.regs
      else Regs two t.regs ∧ t.pc = (HeapService.move).base ∧ t.regs 1 = copied ∧
        t.regs 10 = b ∧ t.regs 11 = ptr ∧ t.regs 12 = word len
  /-- At most one byte is copied, and the end of the contents is stored. -/
  few : len ≤ 1 → ∀ r m b, Body p m E out count cap →
    Body p (copiedOne m b ptr len) E out count cap → EvalHold E r → Regs (tiny b) r →
    (len = 1 → DataAccess p.readable ptr 1 ∧ DataAccess p.writable b 1 ∧ Apart (b, 1) E.range) →
    CheckedArrives p ⟨small, r, m⟩ fun t =>
      t.mem = storeLE 8 (copiedOne m b ptr len) (E.sp + slot + 8#64) (b + word len) ∧ Fin t
  /-- The same after a call to memmove. -/
  finish : 1 < len → ∀ r m b, Body p m E out count cap → EvalHold E r → Regs two r → r 10 = b →
    CheckedArrives p ⟨copied, r, m⟩ fun t =>
      t.mem = storeLE 8 m (E.sp + slot + 8#64) (b + word len) ∧ Fin t

variable {p : Permissions} {E : EvalCall} {out place b ptr v : Word} {count cap len k : Nat}
  {m heap : Memory} {rs : List (Word × Nat)}

/-- The stores to the header change nothing else. -/
theorem headed_changes : Changes [(place, 24)] m (headed m place b len) :=
  ((Changes.store (off := 8) (List.mem_singleton_self _) (by decide) rfl _ _).trans
    (.store (off := 16) (List.mem_singleton_self _) (by decide) rfl _ _)).trans
      (.store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _)

/-- The header names the start and the end of the block. -/
theorem headed_reads : readLE (headed m place b len) place 8 = b ∧
    readLE (headed m place b len) (place + 16#64) 8 = b + word len := by
  constructor <;> rv_norm [headed]

/-- The code can still read all its words after changes to other ranges. -/
theorem Body.keep (h : Body p m E out count cap) (keep : Changes rs m heap)
    (gap : ∀ r ∈ rs, Span p.writable r.1 r.2 ∧ Apart r E.range ∧ Apart r (E.vec, 24) ∧
      Apart r (thirdAt, 8)) : Body p heap E out count cap := by
  have vec (o : Word) (fit : o.toNat + 8 ≤ 24) :
      readLE heap (E.vec + o) 8 = readLE m (E.vec + o) 8 :=
    keep.read (Clear.apart (r := (E.vec + o, 8)) fun r mem =>
      (gap r mem).2.2.1.mono_right (Part.at_ (s := (E.vec, 24)) o 8 fit))
  have frame (o : Word) (fit : (o + 65776#64).toNat + 8 ≤ 67520) :
      readLE heap (E.sp + o) 8 = readLE m (E.sp + o) 8 :=
    keep.read (Clear.apart (r := (E.sp + o, 8)) fun r mem =>
      (gap r mem).2.1.mono_right (E.slot o 8 fit))
  have vec0 := vec 0#64 (by decide)
  rw [BitVec.add_zero] at vec0
  exact { h with
    linked := h.linked.changes keep fun r mem => (gap r mem).1
    first := vec0.trans h.first
    last := (vec _ (by decide)).trans h.last
    stop := (vec _ (by decide)).trans h.stop
    ratio := (keep.read (Clear.apart (r := (thirdAt, 8)) fun r mem =>
      (gap r mem).2.2.2)).trans h.ratio
    alt := (frame _ (by decide)).trans h.alt
    altEnd := (frame _ (by decide)).trans h.altEnd }

end BtcLean.Impl.ISA.RV64.CoreEval
