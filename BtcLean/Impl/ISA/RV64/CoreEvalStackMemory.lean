import BtcLean.Impl.ISA.PinnedMemory
import BtcLean.Impl.ISA.RV64.CoreEvalServices

/-!
  # A memory with the code of the stack opcodes on RV64

  The theorems about the stack opcodes assume that the functions of the
  interpreter, their helpers, the jump table and a few constants are in
  memory. The purpose of this module is to show that these assumptions can
  hold together.

  Checked claims:
  * No two of the ranges overlap.
  * One memory with one permission map has all functions as executable code,
    and the jump table and the constants as data that can be read.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Pinned (Separate lookup mapped sizes within inside words read_words)
open CoreSpend (guardSlot)

/-- The functions of the interpreter and their helpers. -/
def stackCode : List (Word × Array (BitVec 8)) :=
  [Code.eval, .copy, .pop, .verify, .scriptHash, .witness, .pushOnly, .pushOnlyFrom,
    .ripemdConstruct, .ripemdWrite, .ripemdFinalize, .sha1Construct, .sha1Write, .sha1Finalize,
    .guardAcquire].map (fun k => (k.base, k.image)) ++
  [Helper.number, .push, .copy].map fun k => (k.base, k.image)

/-- An address for the stack guard of the thread. -/
def stackCell : Word := 1073741824#64

/-- The constants and the pointer to the stack guard. -/
def stackWords : List (Word × Array (BitVec 8)) :=
  [(thirdAt, words [third, spanThird]), (mostAt, words [most]), (guardSlot, words [stackCell])]

/-- The functions, the jump table, the words and the guard bytes of the static
vectors. -/
def stackRanges : List (Word × Array (BitVec 8)) :=
  stackCode ++ ((coreRV64EvalDispatchBase, coreRV64EvalDispatch) ::
    (stackWords ++ staticGuards.map fun a => (a, #[1#8])))

/-- No two of the ranges overlap. -/
theorem stackRanges_separate : Separate (sizes stackRanges) := by decide +kernel

/-- All of them are in the lower half of the address space. -/
theorem stackRanges_low : ∀ t ∈ sizes stackRanges, t.1 + t.2 < 2 ^ 47 := by decide +kernel

/-- Every function starts at an even address. -/
theorem stackCode_even : ∀ t ∈ sizes stackCode, t.1 % 2 = 0 := by decide +kernel

/-- The permission map. The functions are executable, and all other bytes can
be read and written. -/
def stackPermissions : Permissions where
  readable _ := True
  writable a := stackCode.any (within a) = false
  executable a := stackCode.any (within a) = true
  protectedCode a code := by simp only [code, Bool.true_eq_false, not_false_eq_true]

/-- The memory. -/
def stackMemory : Memory := lookup stackRanges fun _ => 0

private theorem fits {t : Word × Array (BitVec 8)} (mem : t ∈ stackRanges) :
    t.1.toNat + t.2.size < 2 ^ 47 :=
  stackRanges_low _ (List.mem_map_of_mem (f := fun t => (t.1.toNat, t.2.size)) mem)

private theorem held {t : Word × Array (BitVec 8)} (mem : t ∈ stackRanges) :
    Mapped t.1 t.2 stackMemory :=
  mapped stackRanges_separate mem (by have := fits mem; omega)

private theorem runs {t : Word × Array (BitVec 8)} (mem : t ∈ stackCode) :
    Mapped t.1 t.2 stackMemory ∧ TextAccess stackPermissions t.1 t.2.size := by
  have own : t ∈ stackRanges := List.mem_append_left _ mem
  have small := fits own
  exact ⟨held own, stackCode_even _ (List.mem_map_of_mem (f := fun t => (t.1.toNat, t.2.size)) mem),
    by omega, fun i lt => List.any_eq_true.mpr ⟨t, mem, inside (by omega) lt⟩⟩

/-- The functions of the interpreter are in the memory. -/
theorem stackMemory_linked : Linked stackPermissions stackMemory := fun k =>
  runs (t := (k.base, k.image)) (List.mem_append_left _
    (List.mem_map_of_mem (f := fun k : Code => (k.base, k.image)) (by cases k <;> simp)))

/-- So are the helpers. -/
theorem stackMemory_helpers : StackHelpers stackPermissions stackMemory := fun k =>
  runs (t := (k.base, k.image)) (List.mem_append_right _
    (List.mem_map_of_mem (f := fun k : Helper => (k.base, k.image)) (by cases k <;> simp)))

/-- The jump table is in the memory and can be read. -/
theorem stackMemory_table : Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch stackMemory ∧
    Span stackPermissions.readable coreRV64EvalDispatchBase coreRV64EvalDispatch.size :=
  have own : (coreRV64EvalDispatchBase, coreRV64EvalDispatch) ∈ stackRanges :=
    List.mem_append_right stackCode List.mem_cons_self
  ⟨held (t := (coreRV64EvalDispatchBase, coreRV64EvalDispatch)) own,
    by have := fits own; dsimp only at this; omega, fun _ _ => trivial⟩

/-- The constants and the pointer to the stack guard have their values, and
the guard bytes of the static vectors are set. -/
theorem stackMemory_words : readLE stackMemory thirdAt 8 = third ∧
    readLE stackMemory spanAt 8 = spanThird ∧ readLE stackMemory mostAt 8 = most ∧
    readLE stackMemory guardSlot 8 = stackCell ∧
    ∀ g ∈ staticGuards, readLE stackMemory g 1 = 1 := by
  have own {t : Word × Array (BitVec 8)} (mem : t ∈ stackWords) : t ∈ stackRanges :=
    List.mem_append_right stackCode (List.mem_cons_of_mem _ (List.mem_append_left _ mem))
  have first := held (own (t := (thirdAt, words [third, spanThird])) (by simp [stackWords]))
  have limit := held (own (t := (mostAt, words [most])) (by simp [stackWords]))
  have slot := held (own (t := (guardSlot, words [stackCell])) (by simp [stackWords]))
  have next : thirdAt + BitVec.ofNat 64 (8 * 1) = spanAt := by decide
  refine ⟨by simpa using read_words first (i := 0) (by decide),
    next ▸ read_words first (i := 1) (by decide),
    by simpa using read_words limit (i := 0) (by decide),
    by simpa using read_words slot (i := 0) (by decide), fun g mem => ?_⟩
  have here := held (t := (g, #[1#8])) (List.mem_append_right stackCode (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_map_of_mem mem)))) 0 (by simp)
  simp only [BitVec.add_zero] at here
  simp [readLE, here]

end BtcLean.Impl.ISA.RV64.CoreEval
