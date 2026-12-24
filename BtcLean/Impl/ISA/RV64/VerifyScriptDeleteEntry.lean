import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteScan

/-!
  # Entering FindAndDelete with any script code

  The routine saves its registers, rejects an empty pattern and creates
  an empty inline result. It finds the script code either inside its
  object or through the object's pointer.

  Checked claims:
  * The first loop head has no pending byte and an empty result.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open VerifySequenceFixture (imageIndex)
open KeyHash (deleteFrame deleteScratch DeleteLive DeleteSaved codeObject codeBuffer codeData
  codeCount checkFrame AtDelete saveDelete deleteNonempty deleteSave deleteSave_words
  deleteStartFrame deleteInit)
open scoped KeyHash

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m n : Memory} {size : Nat} {array bits data : Word}
  {script code pattern : List UInt8} {s t z : State}

/-- The four words of the empty result and the three spilled words. -/
def initial (m : Memory) (size : Nat) : Memory :=
  let m := store64 m (deleteFrame + 72) 0
  let m := store64 m (deleteFrame + 80) 0
  let m := store64 m (deleteFrame + 88) 0
  let m := store64 m (deleteFrame + 96) 0
  let m := store64 m (deleteFrame + 64) (codeAt size 0)
  let m := store64 m (deleteFrame + 8) resultObject
  store64 m (deleteFrame + 0) (deleteFrame + 64)

set_option maxHeartbeats 800000 in
-- Decode two spilled stores and the first storage test.
/-- Both storage branches meet before the last two spilled addresses. -/
theorem firstHead
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (live : DeleteLive r q) (start : q 27 = codeAt size 0) (stop : q 23 = codeAt size size)
    (same : store64 (store64 m (deleteFrame + 8) resultObject) deleteFrame
      (deleteFrame + 64) = n) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 90, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 114 ∧ Regs r t.regs size 0 0 0 ∧
      t.regs 27 = codeAt size 0 ∧ t.mem = n) := by
  obtain ⟨top, gp, tp, pattern, obj⟩ := live
  have spill : q 2 + 60 = deleteFrame + 60 := by rw [top]
  rv_window mapped ex
  rv_stores mapped ex as spilled with [top]
  exact ⟨_, .refl, rfl, ⟨⟨⟨top, gp, tp, pattern, obj⟩, start, rfl, rfl, stop, spill⟩, rfl⟩,
    start, same⟩

set_option maxHeartbeats 1600000 in
-- Decode five stores on each of the two storage branches.
/-- The first cursor is the start of the stored script code. -/
theorem beginScan
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (live : DeleteLive r q)
    (count : readLE m (codeObject + 28) 4 = word (codeCount size))
    (ptr : 28 < size → readLE m codeObject 8 = codeBuffer) (bound : size ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 60, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 114 ∧ Regs r t.regs size 0 0 0 ∧
      t.regs 27 = codeAt size 0 ∧ t.mem = initial m size) := by
  obtain ⟨top, gp, tp, pattern, obj⟩ := live
  have object : checkFrame + 56 = codeObject := rfl
  rw [object] at obj
  have total : codeCount size < 2 ^ 31 := by
    unfold codeCount
    split <;> omega
  have value : (word (codeCount size)).toNat = codeCount size := word_toNat (by omega)
  rv_window mapped ex
  rw [obj, count, Tokenizer.extend_small total]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as empty with [top]
  rw [value, show (28 : Word).toNat = 28 from rfl]
  by_cases small : size ≤ 28
  · have plain : codeCount size = size := ite_eq_left small
    rw [plain, ite_eq_left (by simp; omega)]
    rv_window empty ex
    rv_stores empty ex as cursor with [top, obj]
    have at₀ : codeAt size 0 = codeObject := by
      rw [codeAt, codeData, ite_eq_left small]
      exact BitVec.add_zero _
    have at₁ : codeAt size size = codeObject + word size := by
      rw [codeAt, codeData, ite_eq_left small]
    rw [word_low (by omega)]
    refine firstHead cursor ex ⟨top, gp, tp, pattern, obj⟩ at₀.symm ?_ ?_
    · rw [at₁, ← obj]
      rfl
    rw [initial, at₀]
    rfl
  have plain : codeCount size = size + 29 := ite_eq_right small
  have at₀ : codeAt size 0 = codeBuffer := by
    rw [codeAt, codeData, ite_eq_right small]
    exact BitVec.add_zero _
  have at₁ : codeAt size size = codeBuffer + word size := by
    rw [codeAt, codeData, ite_eq_right small]
  rw [plain, ite_eq_right (by simp)]
  rv_window empty ex
  have fresh : Framed m (store64 (store64 (store64 (store64 m (deleteFrame + 72) 0)
      (deleteFrame + 80) 0) (deleteFrame + 88) 0) (deleteFrame + 96) 0) deleteFrame 104 := by
    iterate 4
      apply Framed.write
      · decide
    exact fun _ _ _ => rfl
  have loaded := (fresh codeObject 8 (away (by decide))).trans (ptr (by omega))
  rw [obj]
  refine ⟨access (by decide), ?_⟩
  simp only [store64] at loaded
  rw [loaded, unbias (by omega), ← at₀]
  rv_stores empty ex as cursor with [top]
  exact ⟨_, .refl, rfl, ⟨⟨⟨top, gp, tp, pattern, obj⟩, rfl, rfl, rfl,
    at₁.symm ▸ at₀ ▸ rfl, congrArg (· + 60) top⟩, rfl⟩, rfl, rfl⟩

/-- The spilled words describe the first cursor and an empty result. -/
theorem initial_locals (m : Memory) (size : Nat) : Locals (initial m size) size 0 := by
  simp (disch := decide) only [Locals, initial, resultObject, store64,
    DisjointRead.read_field, Scan.read_eight, and_self]

/-- All of these writes end below the saved guard. -/
theorem initial_frame (m : Memory) (size : Nat) :
    Framed m (initial m size) deleteFrame 104 := by
  unfold initial
  iterate 7
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

theorem initial_count (m : Memory) (size : Nat) :
    readLE (initial m size) (deleteFrame + 100) 4 = 0 := by
  simp (disch := decide) only [initial, resultObject, store64, DisjointRead.read_field]
  simp (config := { decide := true }) only [readLE, storeLE, ↓reduceIte]

/-- Saving the registers and creating the result stay in the routine's frame. -/
theorem enterFrame (m : Memory) (r : Nat → Word) (size : Nat) :
    Framed m (initial (deleteSave m r) size) deleteScratch 336 := by
  intro a k gap
  rw [initial_frame _ _ _ _ (gap.storeField 112 104 (by decide)),
    KeyHash.deleteSave_frame _ _ _ _ (gap.storeField 112 224 (by decide))]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The call reaches the first loop head with nothing kept or pending. -/
theorem enter (call : AtDelete array z₀ z bits)
    (inputs : Inputs script code pattern data z.mem) :
    ∃ s, CheckedTrace permissions z s ∧ Framed z.mem s.mem deleteScratch 336 ∧
      Loop script code pattern [] data z.regs 0 0 0 s := by
  have text := inputs.mapped
  have ex := executable .findAndDelete (by decide +kernel)
  have cell : readLE z.mem 0xd04a98 8 = 0x6028 := inputs.image.field inputs.size rfl (by decide)
  obtain ⟨pos, limit, count, _⟩ := inputs.count
  obtain ⟨v, start, next, saved, width, mem⟩ :=
    saveDelete text ex call.live.1 call.args.1 call.args.2 count limit cell inputs.guard
  rw [← call.pc] at start
  obtain ⟨w, shift, pc, live, same⟩ :=
    deleteNonempty (start.mapped text ex.2) ex saved width pos limit
  rw [← next] at shift
  have path : CheckedTrace permissions z w := start.trans shift
  have keep : ∀ i k, i + k ≤ 32 →
      readLE w.mem (codeObject + word i) k = readLE z.mem (codeObject + word i) k := by
    intro i k fits
    rw [same, mem, KeyHash.deleteSave_frame _ _ _ _]
    have low : deleteFrame.toNat = 29840 := rfl
    have high : (codeObject + word i).toNat = 30120 + i := by
      rw [BitVec.toNat_add, word_toNat (by omega)]
      change (30120 + i) % 2 ^ 64 = _
      omega
    all_goals exact away (by omega)
  obtain ⟨s, run, header, regs, cur, init⟩ := beginScan (path.mapped text ex.2) ex live
    ((keep 28 4 (by omega)).trans inputs.code.count)
    (fun long => (keep 0 8 (by omega)).trans (inputs.code.pointer long)) inputs.code.bound
  rw [← pc] at run
  rw [same, mem] at init
  have frame : Framed z.mem s.mem deleteScratch 336 := init.symm ▸ enterFrame _ _ _
  refine ⟨s, path.trans run, frame, header, inputs.after (.frame frame), ?_, regs, cur, ?_, ?_⟩
  · rw [init]
    exact (deleteSave_words _ _).after (initial_frame _ _)
  · rw [init]
    exact initial_locals _ _
  have empty : Core.ScriptRange s.mem (resultData 0) (resultData 0 + word 0) [] :=
    ⟨by decide, by decide, fun i hi => by cases hi⟩
  exact ⟨init ▸ initial_count _ _, fun long => absurd long (by decide), empty⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
