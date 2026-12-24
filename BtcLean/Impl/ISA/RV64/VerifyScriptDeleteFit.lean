import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteInputs

/-!
  # Appending bytes that fit in the current result

  Before each copy the scan compares the new result size with the
  current capacity. An inline result holds 28 bytes. An external result
  holds the capacity stored in the object. In both cases the scan then
  passes a zero-length suffix move to the library.

  Checked claims:
  * An append of at most 28 bytes in total stays in the inline object.
  * An append within the stored capacity stays in the same buffer.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open KeyHash (deleteFrame codeCount)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {size idx len n removed cap : Nat}
  {kept : List UInt8} {s t : State}

/-- The scan is about to shift the empty suffix of its result. The
destination already has room for the n bytes that follow. -/
def AtShift (r : Nat → Word) (size idx len n removed : Nat) (t : State) : Prop :=
  t.pc = coreRV64FindAndDeleteBase + 154 ∧ Cursors r t.regs size idx removed ∧
    t.regs 9 = resultData (len + n) + word len ∧
    t.regs 10 = resultData (len + n) + word len + word n ∧ t.regs 12 = 0 ∧
    t.regs 18 = word n ∧ t.regs 25 = word n ∧ t.regs 27 = codeAt size (idx + n)

/-- At an inline result the scan measures the pending bytes. -/
theorem fitInline
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Regs r q size idx len removed) (locals : Locals m size (idx + n))
    (fit : len + n ≤ 28) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 114, q, m⟩ (fun t =>
      AtShift r size idx len n removed t ∧ t.mem = m) := by
  obtain ⟨cursors, old⟩ := regs
  have held := cursors
  obtain ⟨⟨top, _⟩, pos, _, cap, _⟩ := held
  obtain ⟨_, dst, it⟩ := locals
  rw [codeCount, ite_eq_left (by omega)] at old
  rv_window mapped ex
  rw [top, it, pos, codeAt_sub, old, word_add, cap,
    Tokenizer.extend_small (by omega : n + len < 2 ^ 31), word_toNat (by omega),
    show (28 : Word).toNat = 28 from rfl, ite_eq_right (by simp; omega)]
  refine ⟨access (by decide), ?_⟩
  rv_block mapped 154
  rw [top, dst, old, word_low (by omega : len < 2 ^ 32),
    Tokenizer.extend_small (by omega : n < 2 ^ 31)]
  have at' : resultData (len + n) = resultObject := ite_eq_left fit
  refine ⟨access (by decide), _, .refl, ⟨rfl, cursors.keep ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [at']; rfl
  rw [at', BitVec.add_assoc]; rfl

/-- The tagged size of an external result, without its bias. -/
theorem unbias (bound : len ≤ 15000) :
    (((word (len + 29) + -29).truncate 32).signExtend 64 : Word) = word len := by
  have eq : word (len + 29) + -29 = word len := by
    rw [← word_add, BitVec.add_assoc, show word 29 + -29 = 0 from by decide]
    exact BitVec.add_zero _
  rw [eq, Tokenizer.extend_small (by omega)]

/-- At an external result the scan reads the pointer and the capacity. -/
theorem fitExternal
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Regs r q size idx len removed) (next : q 27 = codeAt size (idx + n))
    (ptr : readLE m resultObject 8 = resultBuffer)
    (room : readLE m (deleteFrame + 80) 4 = word cap) (small : cap ≤ 15000)
    (large : 28 < len) (fit : len + n ≤ cap) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 316, q, m⟩ (fun t =>
      AtShift r size idx len n removed t ∧ t.mem = m) := by
  obtain ⟨cursors, old⟩ := regs
  have held := cursors
  obtain ⟨⟨top, _⟩, pos, _, cap28, _⟩ := held
  rw [codeCount, ite_eq_right (by omega)] at old
  change readLE m (deleteFrame + 72) 8 = _ at ptr
  rv_window mapped ex
  rw [top, ptr, room, pos, next, codeAt_sub, old, unbias (by omega), word_add,
    Tokenizer.extend_small (by omega : cap < 2 ^ 31),
    Tokenizer.extend_small (by omega : len + n < 2 ^ 31), word_toNat (by omega),
    word_toNat (by omega), ite_eq_right (by simp; omega)]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rv_block mapped 154
  rw [Tokenizer.extend_small (by omega : n < 2 ^ 31),
    Tokenizer.extend_small (by omega : len < 2 ^ 31)]
  have at' : resultData (len + n) = resultBuffer := ite_eq_right (by omega)
  refine ⟨_, .refl, ⟨rfl, cursors.keep ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩, rfl⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [at']; rfl
  · rw [at', BitVec.add_assoc]; rfl
  exact next

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
