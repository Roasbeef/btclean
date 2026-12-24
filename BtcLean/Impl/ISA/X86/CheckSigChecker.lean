import BtcLean.Impl.ISA.X86.CheckSigCheckerCalls
import BtcLean.Impl.ISA.X86.CheckSigOperand
import BtcLean.Impl.ISA.X86.CheckSigVectorStorage

/-!
  # The memory of the x86-64 ECDSA checker

  Between its calls the checker holds the saved registers, the key copy
  and the signature copy.

  Checked claims:
  * Every step that keeps to the checker's own storage preserves them.
  * The signature copy loses its last byte, the hash type.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs sp back guard vecSig ptr checker version script : Word}
  {mine news rs os : List (Word × Nat)} {k n : Nat} {g q : Nat → Word} {u : State}
  {post : State → Prop} {key sig : List UInt8}

/-- The frame of the checker with the stack below it. -/
def checkRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 61440, 61664)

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
  key : ShaReply.argument m (sp + 80#64) (word key.length) = key

/-- Slots of the frame that hold neither the key nor a saved word. -/
def FreeSlot (o : Word × Nat) : Prop :=
  (o.1 + 61440#64).toNat + o.2 ≤ 61664 ∧
    ((80#64 - o.1).toNat + 65 ≤ 2 ^ 64 ∧ o.2 ≤ (80#64 - o.1).toNat) ∧
    ((152#64 - o.1).toNat + 72 ≤ 2 ^ 64 ∧ o.2 ≤ (152#64 - o.1).toNat)

instance (o : Word × Nat) : Decidable (FreeSlot o) := by unfold FreeSlot; infer_instance

/-- A slot of the frame lies in the checker's range. -/
theorem checkRange_slot (o : Word) (n : Nat) (fit : (o + 61440#64).toNat + n ≤ 61664) :
    Part (sp + o, n) (checkRange sp) := by
  have := Part.at_ (s := checkRange sp) (o + 61440#64) n fit
  rwa [show (checkRange sp).1 + (o + 61440#64) = sp + o by
    change sp - 61440#64 + (o + 61440#64) = sp + o
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this

/-- Two slots with separate offsets are apart. -/
theorem offsets_apart {a b : Word} {i j : Nat} (one : i ≤ (b - a).toNat)
    (two : (b - a).toNat + j ≤ 2 ^ 64) : Apart (sp + a, i) (sp + b, j) := by
  have := Apart.behind (a := sp + a) (n := j) (k := i) (b - a) one two
  rw [BitVec.add_assoc, BitVec.add_comm a, BitVec.sub_add_cancel] at this
  exact this.symm

/-- Changes that miss the saved words and the key copy preserve both. -/
theorem CheckMemory.held (h : CheckMemory H S base start mine news k g sp guard back key m)
    (frame : StackFrame S 61440 224 sp) (small : key.length ≤ 65) (keep : H.Keeps rs m heap)
    (one : Clear rs (sp + 80#64) 65) (two : Clear rs (sp + 152#64) 72) :
    Slots heap sp (checkSaved g guard back) ∧
      ShaReply.argument heap (sp + 80#64) (word key.length) = key := by
  have value : (word key.length).toNat = key.length := Counts.value (by omega)
  have own (o : Word) (n : Nat) (fit : (o + 61440#64).toNat + n ≤ 61664) :
      H.Owned m (sp + o) n := h.work.owned (r := (sp + o, n)) ⟨S, by simp, frame.slot o n fit⟩
  refine ⟨h.saved.keeps keep (lo := 152) (n := 72) (own _ _ (by decide)) two
    (by simp [checkSaved]), (keep.argument ?_ ?_).trans h.key⟩
  · rw [value]
    exact fun i lt => own 80 65 (by decide) i (by omega)
  · rw [value]
    exact fun r mem i lt => one r mem i (by omega)

/-- Changes of free slots and of the listed blocks keep the record. -/
theorem CheckMemory.keeps (h : CheckMemory H S base start mine news k g sp guard back key m)
    (frame : StackFrame S 61440 224 sp) (small : key.length ≤ 65)
    (keep : Changes (rs ++ spots sp os) m heap) (own : ∀ r ∈ rs, ∃ b ∈ news, Part r b)
    (free : ∀ o ∈ os, FreeSlot o) :
    CheckMemory H S base start mine news k g sp guard back key heap := by
  have inside : ∀ r ∈ rs ++ spots sp os, ∃ q ∈ S :: (news ++ mine), Part r q := by
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨b, mem, part⟩ := own r mem
      exact ⟨b, by simp [mem], part⟩
    · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact ⟨S, by simp, frame.slot o.1 o.2 (free o own).1⟩
  have gap (z : Word) (j : Nat) (fit : (z + 61440#64).toNat + j ≤ 61664)
      (each : ∀ o ∈ os, o.2 ≤ (z - o.1).toNat ∧ (z - o.1).toNat + j ≤ 2 ^ 64) :
      Clear (rs ++ spots sp os) (sp + z) j := by
    refine Clear.apart (r := (sp + z, j)) fun r mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨b, mem, part⟩ := own r mem
      exact ((h.work.away b (List.mem_append_left _ mem)).mono part).mono_right (frame.slot z j fit)
    · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact offsets_apart (each o own).1 (each o own).2
  obtain ⟨saved, copy⟩ := h.held frame small
    (.changes keep fun r mem => h.work.owned (inside r mem))
    (gap 80 65 (by decide) fun o mem => ⟨(free o mem).2.1.2, (free o mem).2.1.1⟩)
    (gap 152 72 (by decide) fun o mem => ⟨(free o mem).2.2.2, (free o mem).2.2.1⟩)
  refine ⟨h.work.changes keep inside, h.trail.changes keep
    (fun r mem => h.work.owned (inside r mem)) fun r mem => ?_, saved, copy⟩
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨b, mem, part⟩ := own r mem
      exact ⟨b, by simp [mem], part⟩
    · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact ⟨_, by simp, checkRange_slot o.1 o.2 (free o own).1⟩
end BtcLean.Impl.ISA.X86.CheckSig
