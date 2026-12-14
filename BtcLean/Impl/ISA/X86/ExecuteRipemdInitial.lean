import BtcLean.Impl.ISA.X86.ExecuteRipemdWrite
import BtcLean.Impl.ISA.RipemdState

/-!
  # Reading the initialized x86-64 RIPEMD-160 state

  Checked claims:
  * The linked stores install the five independent chaining words and
    clear both counters in the 104-byte state.
  * The saved frame pointer, input pointer, both links and all bytes
    outside the callee and spill area survive as specified.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem offset (sp src dst i : Word) :
    sp + src + i - (sp + dst) = src + i - dst := by
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm sp, BitVec.add_sub_cancel]

private theorem atBase (sp : Word) (x : Memory) (v : Word) :
    storeLE 8 x sp v = storeLE 8 x (sp + 0#64) v := by rw [BitVec.add_zero]

/-- Every initial word is in the correct little-endian half and
the two length fields are both zero. -/
theorem ripemdInitial (m : Memory) (sp : Word) :
    Ripemd.Initial (ripemdInit m sp) (sp + 64) := by
  simp only [Ripemd.Initial, Ripemd.StateAt, ripemdInit, clearPair, word, Nat.reduceAdd,
    BitVec.add_assoc, BitVec.reduceAdd]
  rw [atBase sp]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  simp (disch := decide) only [readLE, storeLE, offset, ite_eq_left, ite_eq_right, and_true]
  repeat' constructor

/-- The initial save and output clear stay within the wrapper's frame. -/
theorem ripemdSave_framed (m : Memory) (sp bp ptr : Word) :
    Framed m (ripemdSave m sp bp ptr) sp 216 := by
  unfold ripemdSave
  iterate 6 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- Clearing the digest object leaves every disjoint read unchanged. -/
theorem ripemdClear_framed (m : Memory) (sp : Word) :
    Framed m (ripemdClear m sp) sp 216 := by
  unfold ripemdClear clearPair
  iterate 14 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The final IV stores and argument setup stay in the same frame. -/
theorem ripemdInit_framed (m : Memory) (sp : Word) :
    Framed m (ripemdInit m sp) sp 216 := by
  unfold ripemdInit clearPair
  rw [atBase sp]
  iterate 6 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- These are all the stores before Write. -/
def beforeWrite (m : Memory) (sp bp ptr : Word) : Memory :=
  ripemdInit (ripemdClear (ripemdSave m sp bp ptr) sp) sp

/-- The incoming link and both saved pointers survive the new
Write link and the initialization of the digest. -/
theorem beforeWrite_saved (m : Memory) (sp bp ptr : Word) :
    let heap := beforeWrite m sp bp ptr
    readLE heap sp 8 = btcdAMD64Ripemd160Base + 156 ∧
    readLE heap (sp + 168) 8 = bp ∧
    readLE heap (sp + 176) 8 = readLE m (sp + 176) 8 ∧
    readLE heap (sp + 208) 8 = ptr := by
  refine ⟨Scan.read_eight _ _ _, ?_⟩
  unfold beforeWrite ripemdInit
  rw [atBase sp]
  simp (disch := decide) only [ripemdClear, ripemdSave, clearPair, Nat.reduceAdd, word,
    DisjointRead.read_field, Scan.read_eight, and_self]

end BtcLean.Impl.ISA.X86.Execute
