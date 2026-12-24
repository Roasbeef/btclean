import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteTail

/-!
  # The final append of a deletion gets the room it needs

  The four cases of the previous module are joined into one statement
  about the result object. The allocator's replies are the same ones that
  the scan uses.

  Checked claims:
  * Scanned.room reaches the final move after any deletion.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (move)
open VerifySequenceFixture (executable)
open VerifyWitness (away allocate)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame DeleteSaved codeCount)

set_option maxRecDepth 65536

variable {r : Nat → Word} {idx n removed : Nat}
  {script code pattern kept : List UInt8} {data : Word} {s t : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The routine has made room for n unread bytes after the kept bytes. -/
structure Roomy (script code pattern kept : List UInt8) (data : Word) (r : Nat → Word)
    (idx n removed : Nat) (t : State) : Prop where
  /-- The registers name the unread bytes and their destination. -/
  site : AtFinal r code.length idx kept.length n removed t
  /-- Both arguments and the linked image are intact. -/
  inputs : Inputs script code pattern data t.mem
  /-- The caller's registers can be restored. -/
  saved : DeleteSaved r t.mem
  /-- Adding n to the stored size will give the new tagged size. -/
  count : readLE t.mem (deleteFrame + 100) 4 = word (codeCount (kept.length + n) - n)
  /-- A long result will live in the allocated buffer. -/
  external : 28 < kept.length + n → Allocated t.mem (kept.length + n)
  /-- The kept bytes are already at their final place. -/
  bytes : Core.ScriptRange t.mem (resultData (kept.length + n))
    (resultData (kept.length + n) + word kept.length) kept

/-- An inline result with room for the suffix stays where it is. -/
theorem Scanned.roomInline (h : Scanned script code pattern kept data r idx removed s)
    (rest : s.regs 9 = word n ∧ s.regs 18 = word n) (pos : 0 < removed) (few : removed ≤ 10000)
    (fit : kept.length + n ≤ 28) :
    ∃ t, Steps s t ∧ Roomy script code pattern kept data r idx n removed t ∧
      Reads s.mem t.mem := by
  have ex := executable .findAndDelete (by decide +kernel)
  have old := h.regs.2
  have count := h.result.count
  have bytes := h.result.bytes
  have at₁ : resultData (kept.length + n) = resultObject := ite_eq_left fit
  have at₂ : resultData kept.length = resultObject := ite_eq_left (by omega)
  rw [codeCount, ite_eq_left (by omega)] at old count
  rw [at₂] at bytes
  obtain ⟨t, path, done, mem⟩ :=
    tailInline h.inputs.mapped ex (h.regs.tail rest) old fit pos few
  rw [← h.pc] at path
  refine ⟨t, .checked path, ⟨done, mem ▸ h.inputs, mem ▸ h.saved, ?_, fun _ => by omega, ?_⟩,
    mem ▸ .refl⟩
  · rw [mem, codeCount, ite_eq_left fit, Nat.add_sub_cancel, count]
  rwa [mem, at₁]

/-- An external result keeps its buffer or grows in place. -/
theorem Scanned.roomExternal (h : Scanned script code pattern kept data r idx removed s)
    (rest : s.regs 9 = word n ∧ s.regs 18 = word n) (pos : 0 < removed) (few : removed ≤ 10000)
    (large : 28 < kept.length) (bound : kept.length + n ≤ 10000) :
    ∃ t, Steps s t ∧ Roomy script code pattern kept data r idx n removed t ∧
      Reads s.mem t.mem := by
  have ex := executable .findAndDelete (by decide +kernel)
  have old := h.regs.2
  have count := h.result.count
  have bytes := h.result.bytes
  have at₁ : resultData (kept.length + n) = resultBuffer := ite_eq_right (by omega)
  have at₂ : resultData kept.length = resultBuffer := ite_eq_right (by omega)
  rw [codeCount, ite_eq_right (by omega)] at old count
  rw [at₂] at bytes
  have sized : codeCount (kept.length + n) - n = kept.length + 29 := by
    rw [codeCount, ite_eq_right (by omega)]
    omega
  obtain ⟨ptr, cap, _, limit, room⟩ := h.result.external large
  by_cases fit : kept.length + n ≤ cap
  · obtain ⟨t, path, done, mem⟩ := tailExternal h.inputs.mapped ex (h.regs.tail rest) old ptr
      room limit large fit pos few
    rw [← h.pc] at path
    refine ⟨t, .checked path, ⟨done, mem ▸ h.inputs, mem ▸ h.saved, ?_, fun _ => ?_, ?_⟩,
      mem ▸ .refl⟩
    · rw [mem, sized, count]
    · rw [mem]
      exact ⟨ptr, cap, fit, limit, room⟩
    rwa [mem, at₁]
  have size' : grown (kept.length + n) ≤ 15000 := by unfold grown; omega
  have over : kept.length + n ≤ grown (kept.length + n) := by unfold grown; omega
  obtain ⟨u, path, pc, link, arg, req, tail, wide, used, mem⟩ := tailRealloc h.inputs.mapped ex
    (h.regs.tail rest) old ptr room large (by omega) bound pos few
  rw [← h.pc] at path
  have val := word_toNat (show grown (kept.length + n) < 2 ^ 64 by omega)
  have reply : respondDelete u = some (allocate u resultBuffer) := by
    rw [respondDelete, pc, link, arg, req, val, ite_eq_right (by simp (config := {decide := true})),
      ite_eq_right (by simp (config := {decide := true})), ite_eq_left]
    exact ⟨rfl, .inr rfl, rfl, by omega, size'⟩
  have keep : ∀ j, j ≠ 10 → (allocate u resultBuffer).regs j = u.regs j :=
    fun j ne => by simp [allocate, put, ne]
  have heap : (allocate u resultBuffer).mem = s.mem := mem
  obtain ⟨t, back, done, ptr₂, cap₂, count₂, frame⟩ :=
    tailGrown (len := kept.length) (cap := grown (kept.length + n)) (heap.symm ▸ h.inputs.mapped)
      ex (tail.keep fun j hj => keep j (by rintro rfl; simp at hj)) rfl
      ((keep 22 (by decide)).trans wide) ((keep 21 (by decide)).trans used)
      (by rw [heap]; exact count) large size'
  rw [← link] at back
  rw [heap] at frame
  have same : Inner s.mem t.mem := .object frame (by decide)
  refine ⟨t, (Steps.checked path).trans ((Steps.reply reply).append back), ⟨done,
    h.inputs.after same.reads, savedInner h.saved same, by rw [sized, count₂],
    fun _ => ⟨ptr₂, _, over, size', cap₂⟩, ?_⟩, same.reads⟩
  rw [at₁]
  apply bytes.after
  intro i hi
  have place : (resultBuffer + word i).toNat = 0x4800000 + i := by
    rw [BitVec.toNat_add, word_toNat (by omega), show resultBuffer.toNat = 0x4800000 from rfl]
    omega
  apply KeyHash.byte_of_read
  exact frame _ _ (away (by rw [place, show resultObject.toNat = 29912 from rfl]; omega))

/-- An inline result without room moves to a new buffer. -/
theorem Scanned.roomMalloc (h : Scanned script code pattern kept data r idx removed s)
    (rest : s.regs 9 = word n ∧ s.regs 18 = word n) (pos : 0 < removed) (few : removed ≤ 10000)
    (small : kept.length ≤ 28) (full : 28 < kept.length + n) (bound : kept.length + n ≤ 10000) :
    ∃ t, Steps s t ∧ Roomy script code pattern kept data r idx n removed t ∧
      Reads s.mem t.mem := by
  have ex := executable .findAndDelete (by decide +kernel)
  have old := h.regs.2
  rw [codeCount, ite_eq_left small] at old
  have size' : grown (kept.length + n) ≤ 15000 := by unfold grown; omega
  have over : kept.length + n ≤ grown (kept.length + n) := by unfold grown; omega
  have val := word_toNat (show grown (kept.length + n) < 2 ^ 64 by omega)
  obtain ⟨u, path, pc, link, req, tail, old₁, wide, mem₁⟩ := tailMalloc h.inputs.mapped ex
    (h.regs.tail rest) old small full bound pos few
  rw [← h.pc] at path
  have inputs₁ : Inputs script code pattern data u.mem := mem₁ ▸ h.inputs
  obtain ⟨v, jump, entry, mem, keep⟩ := inputs₁.image.malloc inputs₁.size u.regs
  rw [← pc] at jump
  have link₁ : v.regs 1 = coreRV64FindAndDeleteBase + 1010 :=
    (keep 1 (by decide) (by decide)).trans link
  have reply : respondDelete v = some (allocate v resultBuffer) := by
    rw [respondDelete, ite_eq_left]
    rw [keep 10 (by decide) (by decide), req, val]
    exact ⟨entry, .inr link₁, by omega, size'⟩
  have keep₁ : ∀ j, j ≠ 6 → j ≠ 28 → j ≠ 10 → (allocate v resultBuffer).regs j = u.regs j :=
    fun j x y z => (by simp [allocate, put, z] : _ = v.regs j).trans (keep j x y)
  have heap : (allocate v resultBuffer).mem = s.mem := mem.trans mem₁
  obtain ⟨w, onward, pc₂, link₂, dst, src, amount, tail₂, base₂, old₂, used, wide₂, mem₂⟩ :=
    tailCopy (len := kept.length) (cap := grown (kept.length + n)) (heap.symm ▸ h.inputs.mapped)
      ex (tail.keep fun j hj => keep₁ j (by rintro rfl; simp at hj) (by rintro rfl; simp at hj)
        (by rintro rfl; simp at hj))
      ((keep₁ 22 (by decide) (by decide) (by decide)).trans old₁) rfl
      ((keep₁ 21 (by decide) (by decide) (by decide)).trans wide) small
  rw [← link₁] at onward
  have mem₃ : w.mem = s.mem := mem₂.trans heap
  have inputs₂ : Inputs script code pattern data w.mem := mem₃ ▸ h.inputs
  obtain ⟨x, jump₂, entry₂, mem₄, keep₂⟩ := inputs₂.image.memcpy inputs₂.size w.regs
  rw [← pc₂] at jump₂
  have mem₅ : x.mem = s.mem := mem₄.trans mem₃
  have link₃ : x.regs 1 = coreRV64FindAndDeleteBase + 1034 :=
    (keep₂ 1 (by decide) (by decide)).trans link₂
  have dst₁ : x.regs 10 = resultBuffer := (keep₂ 10 (by decide) (by decide)).trans dst
  have src₁ : x.regs 11 = resultObject := (keep₂ 11 (by decide) (by decide)).trans src
  have amount₁ : (x.regs 12).toNat = kept.length := by
    rw [keep₂ 12 (by decide) (by decide), amount, word_toNat (by omega)]
  have reply₂ : respondDelete x = some (move x) := by
    rw [respondDelete, entry₂, ite_eq_right (by simp (config := {decide := true})), ite_eq_left]
    exact ⟨rfl, .inr link₃, dst₁, src₁, by omega⟩
  have copied : Framed s.mem (move x).mem resultBuffer kept.length := by
    have := move_frame x
    rwa [dst₁, amount₁, mem₅] at this
  have same₃ : Inner s.mem (move x).mem := by
    refine .buffer (off := 0) (width := kept.length) ?_ (by omega)
    rwa [show resultBuffer + word 0 = resultBuffer from by decide]
  have keep₃ : ∀ j, j ≠ 6 → j ≠ 28 → (move x).regs j = w.regs j := keep₂
  obtain ⟨t, back, done, ptr, room, count, frame⟩ :=
    tailAdopt (len := kept.length) (cap := grown (kept.length + n))
      (h.inputs.after same₃.reads).mapped ex
      (tail₂.keep fun j hj => keep₃ j (by rintro rfl; simp at hj) (by rintro rfl; simp at hj))
      ((keep₃ 20 (by decide) (by decide)).trans base₂)
      ((keep₃ 22 (by decide) (by decide)).trans old₂)
      ((keep₃ 25 (by decide) (by decide)).trans used)
      ((keep₃ 21 (by decide) (by decide)).trans wide₂) small full size'
  rw [← link₃] at back
  have same := same₃.trans (.object frame (by decide))
  have run : Steps s t := (Steps.checked (path.trans jump)).trans ((Steps.reply reply).trans
    ((Steps.checked (onward.trans jump₂)).trans ((Steps.reply reply₂).append back)))
  have at₁ : resultData (kept.length + n) = resultBuffer := ite_eq_right (by omega)
  have at₂ : resultData kept.length = resultObject := ite_eq_left small
  have bytes := h.result.bytes
  rw [at₂] at bytes
  refine ⟨t, run, ⟨done, h.inputs.after same.reads, savedInner h.saved same, ?_,
    fun _ => ⟨ptr, _, over, size', room⟩, ?_⟩, same.reads⟩
  · rw [count, codeCount, ite_eq_right (by omega)]
    congr 1
    omega
  rw [at₁]
  apply rangeCopy bytes (by rw [show resultBuffer.toNat = 0x4800000 from rfl]; omega)
  intro i hi
  have place : (resultBuffer + word i).toNat = 0x4800000 + i := by
    rw [BitVec.toNat_add, word_toNat (by omega), show resultBuffer.toNat = 0x4800000 from rfl]
    omega
  have one := KeyHash.byte_of_read (frame (resultBuffer + word i) 1 (away (by
    rw [place, show resultObject.toNat = 29912 from rfl]; omega)))
  have two := move_byte x i (by omega)
  rw [dst₁, src₁, mem₅] at two
  exact one.trans two

/-- Every final append within the interpreter's limit gets the room it needs. -/
theorem Scanned.room (h : Scanned script code pattern kept data r idx removed s)
    (pos : 0 < removed) :
    ∃ t, Steps s t ∧
      Roomy script code pattern kept data r idx (code.length - idx) removed t ∧
      Reads s.mem t.mem := by
  have limit := h.inputs.code.bound
  have within := h.bound
  have short := h.short
  have few := h.few
  by_cases small : kept.length ≤ 28
  · by_cases fit : kept.length + (code.length - idx) ≤ 28
    · exact h.roomInline h.rest pos (by omega) fit
    exact h.roomMalloc h.rest pos (by omega) small (by omega) (by omega)
  exact h.roomExternal h.rest pos (by omega) (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
