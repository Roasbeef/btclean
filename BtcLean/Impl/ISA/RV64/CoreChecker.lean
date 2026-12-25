import BtcLean.Impl.ISA.RV64.CoreCheckerCalls
import BtcLean.Impl.ISA.RV64.CoreCheckerCopy
import BtcLean.Impl.ISA.RV64.CoreNested
import BtcLean.Impl.ISA.RV64.CoreOperand
import BtcLean.Impl.ISA.RV64.CoreTransfer
import BtcLean.Impl.ISA.RV64.CoreVectorStorage
import BtcLean.Impl.ISA.RangeOffsets

/-!
  # The memory of the RV64 ECDSA checker

  Between its calls the checker holds the saved registers, the key copy
  and the signature copy.

  Checked claims:
  * Every step that keeps to the lower part of the frame and to the
    checker's own blocks preserves them.
  * The epilogue returns the bit in the saved register S0.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)
open X86 (Slots Slots.changes Slots.keeps)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell sp back guard a : Word}
  {mine news more rs os : List (Word × Nat)} {j k n : Nat} {g : Nat → Word} {u : State}
  {post : State → Prop} {key body : List UInt8} {ok : Bool}

/-- The frame of the checker with the stack below it. -/
def checkRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 61440, 61440 + 224)

/-- The part of the frame below the key copy. -/
def checkLow (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 61440, 61440 + 64)

/-- What the memory satisfies between two calls of the checker. -/
structure CheckMemory (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (mine news : List (Word × Nat)) (k : Nat) (g : Nat → Word) (sp guard back : Word)
    (key : List UInt8) (m : Memory) : Prop where
  /-- The storage in use. -/
  work : HeapWork H S base m (news ++ mine) k
  /-- The bound on the changes. -/
  trail : HeapTrail H [checkRange sp] start m news
  /-- The caller's registers, the guard and the return address. -/
  saved : Slots m sp (checkSaved g guard back)
  /-- The key copy. -/
  key : ShaReply.argument m (sp + 64#64) (word key.length) = key

/-- A slot of the frame lies in the checker's range. -/
theorem checkRange_slot (o : Word) (n : Nat) (fit : (o + 61440#64).toNat + n ≤ 61440 + 224) :
    Part (sp + o, n) (checkRange sp) := frame_part (depth := 61440) (size := 224) o n fit

/-- A slot below the key copy. -/
theorem checkLow_slot (o : Word) (n : Nat) (fit : (o + 61440#64).toNat + n ≤ 61440 + 64) :
    Part (sp + o, n) (checkLow sp) := frame_part (depth := 61440) (size := 64) o n fit

/-- The lower part belongs to the frame. -/
theorem checkLow_range : Part (checkLow sp) (checkRange sp) := .head (by decide)

/-- Slots above the lower part. -/
theorem checkLow_apart (o : Word) (n : Nat) (one : 61440 + 64 ≤ (o + 61440#64).toNat)
    (two : (o + 61440#64).toNat + n ≤ 2 ^ 64) : Apart (checkLow sp) (sp + o, n) := by
  have := Apart.behind (a := sp - 61440#64) (n := n) (k := 61440 + 64) (o + 61440#64) one two
  rw [show sp - 61440#64 + (o + 61440#64) = sp + o by
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
  exact this.symm

/-- The stack below the checker lies in the lower part. -/
theorem callRange_low : Part (callRange sp) (checkLow sp) :=
  checkLow_slot 18446744073709547520#64 4096 (by decide)

/-- The saved words and the key copy survive a step that keeps to the
lower part and to the checker's blocks. -/
theorem CheckMemory.held (h : CheckMemory H S base start mine news k g sp guard back key m)
    (frame : StackFrame S 61440 224 sp) (small : key.length ≤ 65) (keep : H.Keeps rs m heap)
    (inside : ∀ r ∈ rs, Part r (checkLow sp) ∨ ∃ b ∈ news, Part r b) :
    Slots heap sp (checkSaved g guard back) ∧
      ShaReply.argument heap (sp + 64#64) (word key.length) = key := by
  have value : (word key.length).toNat = key.length := X86.Counts.value (by omega)
  have own (o : Word) (n : Nat) (fit : (o + 61440#64).toNat + n ≤ 61440 + 224) :
      H.Owned m (sp + o) n := h.work.owned (r := (sp + o, n)) ⟨S, by simp, frame.slot o n fit⟩
  have gap (o : Word) (n : Nat) (one : 61440 + 64 ≤ (o + 61440#64).toNat)
      (fit : (o + 61440#64).toNat + n ≤ 61440 + 224) : Clear rs (sp + o) n :=
    Clear.apart (r := (sp + o, n)) fun r mem => (inside r mem).elim
      (fun part => (checkLow_apart o n one (by omega)).mono part) fun ⟨b, own, part⟩ =>
        ((h.work.away b (List.mem_append_left _ own)).mono part).mono_right (frame.slot o n fit)
  refine ⟨h.saved.keeps keep (lo := 136) (n := 88) (own _ _ (by decide))
    (gap _ _ (by decide) (by decide)) (by simp [checkSaved]), (keep.argument ?_ ?_).trans h.key⟩
  · rw [value]
    exact fun i lt => own 64#64 65 (by decide) i (by omega)
  · rw [value]
    exact fun r mem i lt => gap 64#64 65 (by decide) (by decide) r mem i (by omega)

/-- Such a step preserves the record. -/
theorem CheckMemory.step (h : CheckMemory H S base start mine news k g sp guard back key m)
    (frame : StackFrame S 61440 224 sp) (small : key.length ≤ 65) (keep : H.Keeps rs m heap)
    (work : HeapWork H S base heap (more ++ mine) j)
    (trail : HeapTrail H [checkRange sp] start heap more)
    (inside : ∀ r ∈ rs, Part r (checkLow sp) ∨ ∃ b ∈ news, Part r b) :
    CheckMemory H S base start mine more j g sp guard back key heap :=
  have ⟨saved, copy⟩ := h.held frame small keep inside
  ⟨work, trail, saved, copy⟩

/-- The same for stores. -/
theorem CheckMemory.touch (h : CheckMemory H S base start mine news k g sp guard back key m)
    (frame : StackFrame S 61440 224 sp) (small : key.length ≤ 65) (keep : Changes rs m heap)
    (inside : ∀ r ∈ rs, Part r (checkLow sp) ∨ ∃ b ∈ news, Part r b) :
    CheckMemory H S base start mine news k g sp guard back key heap := by
  have part : ∀ r ∈ rs, ∃ q ∈ S :: (news ++ mine), Part r q := fun r mem =>
    (inside r mem).elim (fun part => ⟨S, by simp, (part.trans checkLow_range).trans frame.inside⟩)
      fun ⟨b, own, part⟩ => ⟨b, by simp [own], part⟩
  have own := fun r mem => h.work.owned (part r mem)
  refine h.step frame small (.changes keep own) (h.work.changes keep part)
    (h.trail.changes keep own fun r mem => (inside r mem).elim
      (fun part => ⟨_, by simp, part.trans checkLow_range⟩)
      fun ⟨b, own, part⟩ => ⟨b, by simp [own], part⟩) inside

/-- The condition of a caller on the return of the checker. -/
def Judged (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (k : Nat) (sp back : Word) (g : Nat → Word)
    (mine : List (Word × Nat)) (ok : Bool) : Prop :=
  ∀ v, CallSite (sp + 224#64) g back v → v.regs 10 = (if ok then 1 else 0) →
    H.Keeps [checkRange sp] start v.mem → HeapWork H S base v.mem mine k → Served p lib post v

/-- The epilogue after all storage has been given back. -/
theorem checkerDone (ses : Session p H lib S base cell) (frame : StackFrame S 61440 224 sp)
    (work : HeapWork H S base u.mem mine k) (trail : HeapTrail H [checkRange sp] start u.mem news)
    (saved : Slots u.mem sp (checkSaved g (readLE base cell 8) back)) (even : back.toNat % 2 = 0)
    (pc : u.pc = checkRule + 108) (top : u.regs 2 = sp) (hold : u.regs 20 = cell)
    (kept : ∀ j ∈ [3, 4, 24, 25, 26, 27], u.regs j = g j)
    (bit : u.regs 8 = if ok then 1 else 0)
    (next : Judged p H lib post S base start k sp back g mine ok) : Served p lib post u := by
  obtain ⟨pc0, r0, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨v, path, site, mem, same⟩ := checkerLeave (ses.code work) (frame.room ses) top
    (⟨ses.slotRead, ses.slot work, frame.guardSlot ses, ses.tls, ses.canary work,
      frame.guard ses⟩) hold saved even kept
  exact .code path (next v site (same.trans bit) (mem ▸ trail.keeps) (mem ▸ work))

/-- The vector after the copy: the start, the end and the end of the
block. The block has one more byte than the contents. -/
structure Shortened (sp a : Word) (body : List UInt8) (m : Memory) : Prop where
  /-- The block is not null. -/
  some : a ≠ 0
  /-- The start. -/
  first : readLE m (sp + 8#64) 8 = a
  /-- The end. -/
  last : readLE m (sp + 16#64) 8 = a + word body.length
  /-- The end of the block. -/
  stop : readLE m (sp + 24#64) 8 = a + word (body.length + 1)
  /-- The contents. -/
  body : ShaReply.argument m a (word body.length) = body

/-- The vector survives a step that misses its fields and its block. -/
theorem Shortened.keeps (h : Shortened sp a body m) (frame : StackFrame S 61440 224 sp)
    (work : HeapWork H S base m ((a, body.length + 1) :: mine) k) (short : body.length < 2 ^ 30)
    (keep : H.Keeps rs m heap) (one : ∀ r ∈ rs, Apart r (sp + 8#64, 24))
    (two : ∀ r ∈ rs, Apart r (a, body.length + 1)) : Shortened sp a body heap := by
  have field (o : Word) (fit : (o - 8#64).toNat + 8 ≤ 24)
      (fit2 : (o + BitVec.ofNat 64 61440).toNat + 8 ≤ 61440 + 224) :
      readLE heap (sp + o) 8 = readLE m (sp + o) 8 :=
    keep.read (work.owned (r := (sp + o, 8)) ⟨S, by simp, frame.slot o 8 fit2⟩)
      (Clear.apart (r := (sp + o, 8)) fun r mem => (one r mem).mono_right (.offsets fit))
  have value : (word body.length).toNat = body.length := X86.Counts.value (by omega)
  refine ⟨h.some, (field 8 (by decide) (by decide)).trans h.first,
    (field 16 (by decide) (by decide)).trans h.last,
    (field 24 (by decide) (by decide)).trans h.stop, (keep.argument ?_ ?_).trans h.body⟩
  · rw [value]
    exact work.owned (r := (a, body.length))
      ⟨(a, body.length + 1), by simp, .head (by omega)⟩
  · rw [value]
    exact Clear.apart (r := (a, body.length)) fun r mem => (two r mem).mono_right (.head (by omega))

end BtcLean.Impl.ISA.RV64.CoreSpend
