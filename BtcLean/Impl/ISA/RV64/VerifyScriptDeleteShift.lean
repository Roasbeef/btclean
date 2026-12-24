import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteLoop

/-!
  # Making room for the pending bytes

  Each append first ensures that the result object can hold the new
  size. There are four cases: the bytes fit in the inline object, they
  fit in the current buffer, a first buffer is allocated, or the current
  buffer grows.

  Checked claims:
  * Every append of a script code within the interpreter's limit gets room.
  * The kept bytes, both inputs and all saved registers survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions move)
open VerifySequenceFixture (imageIndex executable)
open VerifyWitness (away allocate)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame DeleteSaved codeCount)

set_option maxRecDepth 65536

variable {r q a : Nat → Word} {m heap : Memory} {idx n size removed cursor : Nat}
  {script code pattern kept : List UInt8} {data : Word} {s t u : State}

/-- The pending registers survive a library call. -/
theorem Pending.keep (h : Pending r q size idx n removed)
    (eq : ∀ j, j ∈ [2, 3, 4, 8, 18, 19, 20, 21, 23, 24, 25, 26, 27] → a j = q j) :
    Pending r a size idx n removed := by
  obtain ⟨cursors, wide, low, next⟩ := h
  refine ⟨cursors.keep ?_, (eq 18 (by decide)).trans wide, (eq 25 (by decide)).trans low,
    (eq 27 (by decide)).trans next⟩
  intro j hj
  apply eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  omega

/-- A range moves with its bytes to a new base address. -/
theorem rangeCopy {src dst stop : Word} (range : Core.ScriptRange m src stop kept)
    (fits : dst.toNat + kept.length < 2 ^ 64)
    (copy : ∀ i, i < kept.length → heap (dst + word i) = m (src + word i)) :
    Core.ScriptRange heap dst (dst + word kept.length) kept := by
  refine ⟨?_, range.bound, fun i hi => (copy i hi).trans (range.contents i hi)⟩
  rw [BitVec.toNat_add, word_toNat (by omega), Nat.mod_eq_of_lt fits]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The scan has made room for n bytes after the kept bytes. -/
structure Shifted (script code pattern kept : List UInt8) (data : Word) (r : Nat → Word)
    (idx n removed : Nat) (t : State) : Prop where
  /-- The registers name both ends of the pending bytes. -/
  site : AtShift r code.length idx kept.length n removed t
  /-- Both arguments and the linked image are intact. -/
  inputs : Inputs script code pattern data t.mem
  /-- The caller's registers can be restored. -/
  saved : DeleteSaved r t.mem
  /-- The cursor is in memory. -/
  locals : Locals t.mem code.length (idx + n)
  /-- Adding n to the stored size will give the new tagged size. -/
  count : readLE t.mem (deleteFrame + 100) 4 = word (codeCount (kept.length + n) - n)
  /-- A long result will live in the allocated buffer. -/
  external : 28 < kept.length + n → Allocated t.mem (kept.length + n)
  /-- The kept bytes are already at their final place. -/
  bytes : Core.ScriptRange t.mem (resultData (kept.length + n))
    (resultData (kept.length + n) + word kept.length) kept

/-- The linked code of the deletion routine at any point of the scan. -/
theorem Inputs.mapped (h : Inputs script code pattern data m) :
    Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m :=
  h.image.mapped h.size (imageIndex coreRV64FindAndDeleteBase) rfl (by decide +kernel)

/-- An inline result with room for the new bytes stays where it is. -/
theorem Loop.shiftInline (h : Loop script code pattern kept data r idx (idx + n) removed s)
    (fit : kept.length + n ≤ 28) :
    ∃ t, Steps s t ∧ Shifted script code pattern kept data r idx n removed t ∧
      Reads s.mem t.mem := by
  have ex := executable .findAndDelete (by decide +kernel)
  have site := h.pc
  rw [ite_eq_left (by omega)] at site
  obtain ⟨t, path, done, mem⟩ := fitInline h.inputs.mapped ex h.regs h.locals fit
  rw [← site] at path
  have at₁ : resultData (kept.length + n) = resultObject := ite_eq_left fit
  have at₂ : resultData kept.length = resultObject := ite_eq_left (by omega)
  have count := h.result.count
  have bytes := h.result.bytes
  rw [codeCount, ite_eq_left (by omega)] at count
  rw [at₂] at bytes
  refine ⟨t, .checked path, ⟨done, mem ▸ h.inputs, mem ▸ h.saved, mem ▸ h.locals, ?_,
    fun _ => by omega, ?_⟩, mem ▸ .refl⟩
  · rw [mem, codeCount, ite_eq_left fit, Nat.add_sub_cancel, count]
  rwa [mem, at₁]

/-- An external result with enough capacity keeps its buffer. -/
theorem Loop.shiftExternal {cap : Nat}
    (h : Loop script code pattern kept data r idx (idx + n) removed s)
    (large : 28 < kept.length) (small : cap ≤ 15000)
    (room : readLE s.mem (deleteFrame + 80) 4 = word cap) (fit : kept.length + n ≤ cap) :
    ∃ t, Steps s t ∧ Shifted script code pattern kept data r idx n removed t ∧
      Reads s.mem t.mem := by
  have ex := executable .findAndDelete (by decide +kernel)
  have site := h.pc
  rw [ite_eq_right (by omega)] at site
  have ptr := (h.result.external large).1
  obtain ⟨t, path, done, mem⟩ :=
    fitExternal h.inputs.mapped ex h.regs h.next ptr room small large fit
  rw [← site] at path
  have at₁ : resultData (kept.length + n) = resultBuffer := ite_eq_right (by omega)
  have at₂ : resultData kept.length = resultBuffer := ite_eq_right (by omega)
  have count := h.result.count
  have bytes := h.result.bytes
  rw [codeCount, ite_eq_right (by omega)] at count
  rw [at₂] at bytes
  refine ⟨t, .checked path, ⟨done, mem ▸ h.inputs, mem ▸ h.saved, mem ▸ h.locals, ?_,
    fun _ => ?_, ?_⟩, mem ▸ .refl⟩
  · rw [mem, codeCount, ite_eq_right (by omega), count]
    congr 1
    omega
  · rw [mem]
    exact ⟨ptr, cap, fit, small, room⟩
  rwa [mem, at₁]

/-- A full external result grows in place. -/
theorem Loop.shiftGrow {cap : Nat}
    (h : Loop script code pattern kept data r idx (idx + n) removed s)
    (large : 28 < kept.length)
    (room : readLE s.mem (deleteFrame + 80) 4 = word cap) (full : cap < kept.length + n)
    (bound : kept.length + n ≤ 10000) :
    ∃ t, Steps s t ∧ Shifted script code pattern kept data r idx n removed t ∧
      Reads s.mem t.mem := by
  have ex := executable .findAndDelete (by decide +kernel)
  have site := h.pc
  rw [ite_eq_right (by omega)] at site
  have ptr := (h.result.external large).1
  have size' : grown (kept.length + n) ≤ 15000 := by unfold grown; omega
  have over : kept.length + n ≤ grown (kept.length + n) := by unfold grown; omega
  obtain ⟨u, path, pc, link, arg, req, pend, wide, used, frame⟩ :=
    askRealloc h.inputs.mapped ex h.regs h.next ptr room large full bound
  rw [← site] at path
  have val := word_toNat (show grown (kept.length + n) < 2 ^ 64 by omega)
  have reply : respondDelete u = some (allocate u resultBuffer) := by
    rw [respondDelete, pc, link, arg, req, val, ite_eq_right (by simp (config := {decide := true})),
      ite_eq_right (by simp (config := {decide := true})), ite_eq_left]
    exact ⟨rfl, .inl rfl, rfl, by omega, size'⟩
  have same₁ : Inner s.mem u.mem := .spill frame
  have inputs₁ := h.inputs.after same₁.reads
  have keep : ∀ j, j ≠ 10 → (allocate u resultBuffer).regs j = u.regs j :=
    fun j ne => by simp [allocate, put, ne]
  have pend₁ : Pending r (allocate u resultBuffer).regs code.length idx n removed :=
    pend.keep fun j hj => keep j (by rintro rfl; simp at hj)
  obtain ⟨t, back, done, ptr₂, cap₂, frame₂⟩ :=
    adoptGrowth (len := kept.length) (cap := grown (kept.length + n)) inputs₁.mapped ex pend₁ rfl
      ((keep 9 (by decide)).trans wide) used large size'
  rw [← link] at back
  have same₂ : Inner u.mem t.mem := .object frame₂ (by decide)
  have same := same₁.trans same₂
  have at₁ : resultData (kept.length + n) = resultBuffer := ite_eq_right (by omega)
  have at₂ : resultData kept.length = resultBuffer := ite_eq_right (by omega)
  have count := h.result.count
  have bytes := h.result.bytes
  rw [codeCount, ite_eq_right (by omega)] at count
  rw [at₂] at bytes
  refine ⟨t, (Steps.checked path).trans ((Steps.reply reply).append back), ⟨done,
    h.inputs.after same.reads, savedInner h.saved same, h.locals.inner same, ?_,
    fun _ => ⟨ptr₂, _, over, size', cap₂⟩, ?_⟩, same.reads⟩
  · rw [frame₂ _ _ (away (by decide)), frame _ _ (away (by decide)), count, codeCount,
      ite_eq_right (by omega)]
    congr 1
    omega
  rw [at₁]
  apply bytes.after
  intro i hi
  have place : (resultBuffer + word i).toNat = 0x4800000 + i := by
    rw [BitVec.toNat_add, word_toNat (by omega), show resultBuffer.toNat = 0x4800000 from rfl]
    omega
  apply KeyHash.byte_of_read
  exact (frame₂ _ _ (away (by rw [place, show resultObject.toNat = 29912 from rfl]; omega))).trans
    (frame _ _ (away (by rw [place, show (deleteFrame + 16).toNat = 29856 from rfl]; omega)))

/-- An inline result without room moves to a new buffer. -/
theorem Loop.shiftMalloc
    (h : Loop script code pattern kept data r idx (idx + n) removed s)
    (small : kept.length ≤ 28) (full : 28 < kept.length + n) (bound : kept.length + n ≤ 10000) :
    ∃ t, Steps s t ∧ Shifted script code pattern kept data r idx n removed t ∧
      Reads s.mem t.mem := by
  have ex := executable .findAndDelete (by decide +kernel)
  have site := h.pc
  rw [ite_eq_left small] at site
  have size' : grown (kept.length + n) ≤ 15000 := by unfold grown; omega
  have over : kept.length + n ≤ grown (kept.length + n) := by unfold grown; omega
  have val := word_toNat (show grown (kept.length + n) < 2 ^ 64 by omega)
  obtain ⟨u, path, pc, link, req, pend, old, spilled, frame⟩ :=
    askMalloc h.inputs.mapped ex h.regs h.locals small full bound
  rw [← site] at path
  have same₁ : Inner s.mem u.mem := .spill frame
  have inputs₁ := h.inputs.after same₁.reads
  obtain ⟨v, jump, entry, mem, keep⟩ := inputs₁.image.malloc inputs₁.size u.regs
  rw [← pc] at jump
  have link₁ : v.regs 1 = coreRV64FindAndDeleteBase + 490 :=
    (keep 1 (by decide) (by decide)).trans link
  have reply : respondDelete v = some (allocate v resultBuffer) := by
    rw [respondDelete, ite_eq_left]
    rw [keep 10 (by decide) (by decide), req, val]
    exact ⟨entry, .inl link₁, by omega, size'⟩
  have keep₁ : ∀ j, j ≠ 6 → j ≠ 28 → j ≠ 10 → (allocate v resultBuffer).regs j = u.regs j :=
    fun j x y z => (by simp [allocate, put, z] : _ = v.regs j).trans (keep j x y)
  have pend₁ : Pending r (allocate v resultBuffer).regs code.length idx n removed :=
    pend.keep fun j hj => keep₁ j (by rintro rfl; simp at hj) (by rintro rfl; simp at hj)
      (by rintro rfl; simp at hj)
  have mapped₁ := inputs₁.mapped
  rw [← mem] at mapped₁ spilled
  obtain ⟨w, onward, pc₂, link₂, dst, src, amount, pend₂, nine, old₂, used, cap₂, frame₂⟩ :=
    askCopy (len := kept.length) (m := (allocate v resultBuffer).mem) mapped₁ ex pend₁
      ((keep₁ 22 (by decide) (by decide) (by decide)).trans old) rfl spilled small size'
  rw [← link₁] at onward
  have same₂ : Inner u.mem w.mem := by
    rw [← mem]
    exact .spill frame₂
  have inputs₂ := inputs₁.after same₂.reads
  obtain ⟨x, jump₂, entry₂, mem₂, keep₂⟩ := inputs₂.image.memcpy inputs₂.size w.regs
  rw [← pc₂] at jump₂
  have link₃ : x.regs 1 = coreRV64FindAndDeleteBase + 518 :=
    (keep₂ 1 (by decide) (by decide)).trans link₂
  have dst₁ : x.regs 10 = resultBuffer := (keep₂ 10 (by decide) (by decide)).trans dst
  have src₁ : x.regs 11 = resultObject := (keep₂ 11 (by decide) (by decide)).trans src
  have amount₁ : (x.regs 12).toNat = kept.length := by
    rw [keep₂ 12 (by decide) (by decide), amount, word_toNat (by omega)]
  have reply₂ : respondDelete x = some (move x) := by
    rw [respondDelete, entry₂, ite_eq_right (by simp (config := {decide := true})), ite_eq_left]
    exact ⟨rfl, .inl link₃, dst₁, src₁, by omega⟩
  have copied : Framed w.mem (move x).mem resultBuffer kept.length := by
    have := move_frame x
    rwa [dst₁, amount₁, mem₂] at this
  have same₃ : Inner w.mem (move x).mem := by
    refine .buffer (off := 0) (width := kept.length) ?_ (by omega)
    rwa [show resultBuffer + word 0 = resultBuffer from by decide]
  have inputs₃ := inputs₂.after same₃.reads
  have pend₃ : Pending r (move x).regs code.length idx n removed :=
    pend₂.keep fun j hj => keep₂ j (by rintro rfl; simp at hj) (by rintro rfl; simp at hj)
  have buffer : resultBuffer.toNat = 0x4800000 := rfl
  obtain ⟨t, back, done, ptr, room, count, frame₃⟩ :=
    adoptBuffer (len := kept.length) (cap := grown (kept.length + n)) inputs₃.mapped ex pend₃
      ((keep₂ 22 (by decide) (by decide)).trans old₂)
      ((keep₂ 9 (by decide) (by decide)).trans nine)
      ((copied _ _ (away (by
        rw [show (deleteFrame + 16).toNat = 29856 from rfl]; omega))).trans used)
      ((copied _ _ (away (by
        rw [show (deleteFrame + 24).toNat = 29864 from rfl]; omega))).trans cap₂)
      small size' full
  rw [← link₃] at back
  have same₄ : Inner (move x).mem t.mem := .object frame₃ (by decide)
  have same := ((same₁.trans same₂).trans same₃).trans same₄
  have run : Steps s t := (Steps.checked (path.trans jump)).trans ((Steps.reply reply).trans
    ((Steps.checked (onward.trans jump₂)).trans ((Steps.reply reply₂).append back)))
  have at₁ : resultData (kept.length + n) = resultBuffer := ite_eq_right (by omega)
  have at₂ : resultData kept.length = resultObject := ite_eq_left small
  have bytes := h.result.bytes
  rw [at₂] at bytes
  refine ⟨t, run, ⟨done, h.inputs.after same.reads, savedInner h.saved same,
    h.locals.inner same, ?_, fun _ => ⟨ptr, _, over, size', room⟩, ?_⟩, same.reads⟩
  · rw [count, codeCount, ite_eq_right (by omega)]
    congr 1
    omega
  rw [at₁]
  apply rangeCopy bytes (by rw [show resultBuffer.toNat = 0x4800000 from rfl]; omega)
  intro i hi
  have place : (resultBuffer + word i).toNat = 0x4800000 + i := by
    rw [BitVec.toNat_add, word_toNat (by omega), show resultBuffer.toNat = 0x4800000 from rfl]
    omega
  have from' : (resultObject + word i).toNat = 29912 + i := by
    rw [BitVec.toNat_add, word_toNat (by omega), show resultObject.toNat = 29912 from rfl]
    omega
  have one := KeyHash.byte_of_read (frame₃ (resultBuffer + word i) 1 (away (by
    rw [place, show resultObject.toNat = 29912 from rfl]; omega)))
  have two := move_byte x i (by omega)
  rw [dst₁, src₁, mem₂] at two
  have three := KeyHash.byte_of_read (frame₂ (resultObject + word i) 1 (away (by
    rw [from', show (deleteFrame + 16).toNat = 29856 from rfl]; omega)))
  have four := KeyHash.byte_of_read (frame (resultObject + word i) 1 (away (by
    rw [from', show (deleteFrame + 16).toNat = 29856 from rfl]; omega)))
  exact one.trans (two.trans (three.trans ((congrFun mem _).trans four)))

/-- Every append within the interpreter's limit gets the room it needs. -/
theorem Loop.shift
    (h : Loop script code pattern kept data r idx (idx + n) removed s)
    (bound : kept.length + n ≤ 10000) :
    ∃ t, Steps s t ∧ Shifted script code pattern kept data r idx n removed t ∧
      Reads s.mem t.mem := by
  by_cases small : kept.length ≤ 28
  · by_cases fit : kept.length + n ≤ 28
    · exact h.shiftInline fit
    exact h.shiftMalloc small (by omega) bound
  obtain ⟨_, cap, _, limit, room⟩ := h.result.external (by omega)
  by_cases fit : kept.length + n ≤ cap
  · exact h.shiftExternal (by omega) limit room fit
  exact h.shiftGrow (by omega) room (by omega) bound

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
