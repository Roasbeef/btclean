import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteJoin
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteLeave

/-!
  # Handing the result of a deletion to the caller

  The routine frees the caller's old buffer when it has one. It then
  copies all fields of the local result object over the caller's object,
  so the caller takes over the result's buffer.

  Checked claims:
  * releaseOld asks for the old buffer exactly when the code was long.
  * publishResult copies the object fields to the caller.
  * publish_size, publish_pointer and publish_byte read them back.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame codeObject codeBuffer codeCount CountRegs read_storeWord)
open scoped KeyHash

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {i size idx removed len : Nat} {s t : State}

/-- The routine tests whether the caller's old bytes are external. -/
theorem releaseOld
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Copying r q size idx removed) (bound : size ≤ 10000)
    (count : readLE m (codeObject + 28) 4 = word (codeCount size))
    (ptr : 28 < size → readLE m codeObject 8 = codeBuffer) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 624, q, m⟩ (fun t =>
      Copying r t.regs size idx removed ∧ t.regs 18 = q 18 ∧ t.mem = m ∧
      (size ≤ 28 ∧ t.pc = coreRV64FindAndDeleteBase + 634 ∨
        28 < size ∧ t.pc = coreRV64FreePLTBase ∧ t.regs 10 = codeBuffer ∧
          t.regs 1 = coreRV64FindAndDeleteBase + 900)) := by
  have obj := regs.1.2.2.2
  have total : codeCount size < 2 ^ 31 := by
    unfold codeCount
    split <;> omega
  rv_window mapped ex
  rw [obj, count, Tokenizer.extend_small total, word_toNat (by omega),
    show (28 : Word).toNat = 28 from rfl]
  refine ⟨access (by decide), ?_⟩
  by_cases small : size ≤ 28
  · rw [codeCount, ite_eq_left small, ite_eq_right (by simp; omega)]
    refine ⟨_, .refl, ?_, rfl, rfl, .inl ⟨small, rfl⟩⟩
    simpa (config := { decide := true }) only [Copying, put_apply, ↓reduceIte] using regs
  rw [codeCount, ite_eq_right small, ite_eq_left (by simp)]
  rv_window mapped ex
  rw [obj, ptr (by omega)]
  refine ⟨access (by decide), _, .refl, ?_, rfl, rfl, .inr ⟨by omega, rfl, rfl, rfl⟩⟩
  simpa (config := { decide := true }) only [Copying, put_apply, ↓reduceIte] using regs

/-- The five interleaved loads and stores of the object assignment.
Each load uses the memory in effect at that point. -/
def publish (m : Memory) (count : Word) : Memory :=
  let a := readLE m (deleteFrame + 72) 8
  let b := BitVec.signExtend 64 ((readLE m (deleteFrame + 96) 4).truncate 32)
  let m := storeLE 4 m (codeObject + 28) count
  let m := store64 m codeObject a
  let c := readLE m (deleteFrame + 80) 8
  let m := storeLE 4 m (codeObject + 24) b
  let m := store64 m (codeObject + 8) c
  let d := readLE m (deleteFrame + 88) 8
  store64 m (codeObject + 16) d

/-- The assignment writes only the caller's 32-byte object. -/
theorem publish_frame (m : Memory) (count : Word) :
    Framed m (publish m count) codeObject 32 := by
  have none : Framed m m codeObject 32 := fun _ _ _ => rfl
  exact Framed.write (by decide) (Framed.write (by decide) (Framed.write (by decide)
    (frameStore (off := 0) (by decide) (by decide) (Framed.write (by decide) none))))

/-- The fields of the local object replace those of the caller's object. -/
theorem publishResult
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Copying r q size idx removed) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 634, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 772 ∧ CountRegs r t.regs removed ∧
      t.mem = publish m (q 18)) := by
  obtain ⟨⟨top, gp, tp, obj⟩, _, found, _⟩ := regs
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rv_stores mapped ex as first with [obj, top]
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rv_stores first ex as next with [obj, top]
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rv_stores next ex as final with [obj]
  exact ⟨_, .refl, rfl, ⟨top, gp, tp, found⟩, rfl⟩

/-- A little-endian word determines each of its bytes. -/
theorem word_byte (m : Memory) (p : Word) {i k : Nat} (hi : i < k) (small : k ≤ 8) :
    ((readLE m p k) >>> (8 * i)).truncate 8 = m (p + word i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases k <;> interval_cases i <;> interval_cases j <;> simp [readLE, word]

/-- Equal words at two addresses consist of equal bytes. -/
theorem byte_of_word {p a : Word} {k : Nat} (same : readLE heap p k = readLE m a k) (hi : i < k)
    (small : k ≤ 8) : heap (p + word i) = m (a + word i) := by
  rw [← word_byte heap p hi small, ← word_byte m a hi small, same]

/-- A store at a lower or higher constant address leaves a field in place. -/
theorem read_apart {a p : Word} {k n : Nat}
    (apart : a.toNat + k ≤ 2 ^ 64 ∧ p.toNat + n ≤ 2 ^ 64 ∧
      (a.toNat + k ≤ p.toNat ∨ p.toNat + n ≤ a.toNat)) (m : Memory) (v : Word) :
    readLE (storeLE k m a v) p n = readLE m p n :=
  DisjointRead.read_store (away apart) m v

/-- The caller's size field holds the new tagged size. -/
theorem publish_size (m : Memory) {n : Nat} (small : n < 2 ^ 32) :
    readLE (publish m (word n)) (codeObject + 28) 4 = word n := by
  unfold publish
  dsimp only [store64]
  simp (disch := decide) only [read_apart]
  exact read_storeWord _ _ small

/-- The first word of the caller's object is the result's pointer or its first bytes. -/
theorem publish_first (m : Memory) (count : Word) :
    readLE (publish m count) codeObject 8 = readLE m resultObject 8 := by
  rw [show resultObject = deleteFrame + 72 from rfl]
  unfold publish
  dsimp only [store64]
  simp (disch := decide) only [read_apart, Scan.read_eight]

theorem publish_second (m : Memory) (count : Word) :
    readLE (publish m count) (codeObject + 8) 8 = readLE m (deleteFrame + 80) 8 := by
  unfold publish
  dsimp only [store64]
  simp (disch := decide) only [read_apart, Scan.read_eight]

theorem publish_third (m : Memory) (count : Word) :
    readLE (publish m count) (codeObject + 16) 8 = readLE m (deleteFrame + 88) 8 := by
  unfold publish
  dsimp only [store64]
  simp (disch := decide) only [read_apart, Scan.read_eight]

theorem publish_last (m : Memory) (count : Word) :
    readLE (publish m count) (codeObject + 24) 4 = readLE m (deleteFrame + 96) 4 := by
  unfold publish
  dsimp only [store64]
  simp (disch := decide) only [read_apart]
  rw [KeyHash.readStoredSize]
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp [BitVec.getElem_signExtend]

/-- Every inline byte of the caller's object comes from the local object. -/
theorem publish_byte (m : Memory) (count : Word) (hi : i < 28) :
    publish m count (codeObject + word i) = m (resultObject + word i) := by
  have split : ∀ b j : Nat, b + j = i → ∀ p : Word, p + word i = p + word b + word j := by
    intro b j sum p
    rw [BitVec.add_assoc, word_add, sum]
  by_cases one : i < 8
  · exact byte_of_word (publish_first m count) one (by decide)
  by_cases two : i < 16
  · rw [split 8 (i - 8) (by omega), split 8 (i - 8) (by omega)]
    exact byte_of_word (publish_second m count) (by omega) (by decide)
  by_cases three : i < 24
  · rw [split 16 (i - 16) (by omega), split 16 (i - 16) (by omega)]
    exact byte_of_word (publish_third m count) (by omega) (by decide)
  rw [split 24 (i - 24) (by omega), split 24 (i - 24) (by omega)]
  exact byte_of_word (publish_last m count) (by omega) (by decide)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
