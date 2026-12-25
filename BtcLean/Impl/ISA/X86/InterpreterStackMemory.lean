import BtcLean.Impl.ISA.PinnedMemory
import BtcLean.Impl.ISA.X86.InterpreterHelpers

/-!
  # A memory with the code of the stack opcodes on x86-64

  The theorems about the stack opcodes assume that the functions of the
  interpreter, their helpers and the jump table are in memory. The purpose of
  this module is to show that these assumptions can hold together.

  Checked claims:
  * No two of the ranges overlap.
  * One memory with one permission map has all functions as executable code
    and the jump table as data that can be read.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Pinned (Separate lookup mapped sizes within inside place)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The functions of the interpreter. -/
def stackCode : List (Word × Array (BitVec 8)) :=
  [Code.eval, .copy, .pop, .verify, .scriptHash, .witness, .pushOnly, .pushOnlyFrom,
    .ripemdConstruct, .ripemdWrite, .ripemdFinalize].map (fun k => (k.base, k.image)) ++
  [Helper.number, .push, .range, .lockTime, .sequence, .sha1Construct, .sha1Write,
    .sha1Finalize].map fun k => (k.base, k.image)

/-- The functions and the jump table. -/
def stackRanges : List (Word × Array (BitVec 8)) :=
  stackCode ++ [(coreAMD64EvalDispatchBase, coreAMD64EvalDispatch)]

/-- No two of the ranges overlap. -/
theorem stackRanges_separate : Separate (sizes stackRanges) := by decide +kernel

/-- All of them are in the user's half of the address space. -/
theorem stackRanges_low : ∀ t ∈ sizes stackRanges, t.1 + t.2 < 2 ^ 47 := by decide +kernel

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

private theorem span {permit : Word → Prop} {t : Word × Array (BitVec 8)} (mem : t ∈ stackRanges)
    (each : ∀ i, i < t.2.size → permit (t.1 + BitVec.ofNat 64 i)) :
    UserSpan permit t.1 t.2.size := by
  have small := fits mem
  refine ⟨by omega, fun i lt => ⟨?_, each i lt⟩⟩
  rw [place (by omega) lt]
  omega

private theorem runs {t : Word × Array (BitVec 8)} (mem : t ∈ stackCode) :
    Mapped t.1 t.2 stackMemory ∧ UserSpan stackPermissions.executable t.1 t.2.size := by
  have own : t ∈ stackRanges := List.mem_append_left _ mem
  refine ⟨held own, span own fun i lt => List.any_eq_true.mpr ⟨t, mem, inside ?_ lt⟩⟩
  have := fits own
  omega

/-- The functions of the interpreter are in the memory. -/
theorem stackMemory_linked : Linked stackPermissions stackMemory := fun k =>
  runs (t := (k.base, k.image)) (List.mem_append_left _
    (List.mem_map_of_mem (f := fun k : Code => (k.base, k.image)) (by cases k <;> simp)))

/-- So are the helpers. -/
theorem stackMemory_helpers : StackHelpers stackPermissions stackMemory := fun k =>
  runs (t := (k.base, k.image)) (List.mem_append_right _
    (List.mem_map_of_mem (f := fun k : Helper => (k.base, k.image)) (by cases k <;> simp)))

/-- The jump table is in the memory and can be read. -/
theorem stackMemory_table : Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch stackMemory ∧
    UserSpan stackPermissions.readable coreAMD64EvalDispatchBase coreAMD64EvalDispatch.size :=
  have own : (coreAMD64EvalDispatchBase, coreAMD64EvalDispatch) ∈ stackRanges :=
    List.mem_append_right stackCode List.mem_cons_self
  ⟨held (t := (coreAMD64EvalDispatchBase, coreAMD64EvalDispatch)) own,
    span (t := (coreAMD64EvalDispatchBase, coreAMD64EvalDispatch)) own fun _ _ => trivial⟩

end BtcLean.Impl.ISA.X86.Interpreter
