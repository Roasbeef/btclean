import BtcLean.Impl.ISA.X86.Scan
import BtcLean.Impl.ISA.Frame

/-!
  # Entry to the linked x86-64 OP_SUCCESS scanner

  Execute the stack check, frame setup and tokenizer initialization from
  the linked bytes. Prove after each store that the next block remains mapped.

  Checked claims:
  * With sufficient stack, the scanner returns the Lean result given the
    initial heap relation and the linked Next contract.
-/

namespace BtcLean.Impl.ISA.X86.Scan

open BtcLean.Impl.Btcd.RiscV (Word Memory store64 storeLE readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Scan

set_option maxRecDepth 8192

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

private def setSlice (sp : Word) (r : Nat → Word) (m : Memory) : Memory :=
  let data := store64 (store64 (store64 m (sp + 8) (r 0)) (sp + 16) (r 3))
    (sp + 24) (r 1)
  storeLE 4 data (sp + 40) (-1)

/-- RSP after the saved frame pointer and 96 bytes of locals. -/
def frame (rsp : Word) : Word := rsp - 8 - 96

/-- The six vector stores overlap in the last two writes to the zeroed
tokenizer. The scanner then publishes the slice and initial ordinal. -/
def initMemory (r : Nat → Word) (m : Memory) : Memory :=
  let sp := frame (r 4)
  let saved := store64 (store64 m (r 4 - 8) (r 5)) (sp + 112) (r 0)
  let cleared := [8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 80, 88].foldl
    (fun heap off => store64 heap (sp + off) 0) saved
  setSlice sp r cleared

private theorem resume {pc fs : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
    {flags : Flags} (valid : Mapped btcdAMD64ScanBase btcdAMD64Scan m)
    (run : Mapped btcdAMD64ScanBase btcdAMD64Scan m → Finishes ⟨pc, r, flags, m, fs⟩ post) :
    Finishes ⟨pc, r, flags, m, fs⟩ post := run valid

local macro "initialize " safe:ident : tactic =>
  `(tactic|
    (apply resume
     · apply mapped_store $safe
       · decide
       · assumption
     intro current
     x86_block current 87))

local macro "clearPair " safe:ident low:ident high:ident : tactic =>
  `(tactic|
    (simp only [zeroAdd, ($low), ($high)]
     apply resume
     · apply mapped_store $safe
       · decide
       · apply mapped_store $safe
         · decide
         · assumption
     intro current
     x86_block current 87))

/-- With room for the stack frame and the Go ABI zero vector, the scanner
computes the Lean OP_SUCCESS result if the initialized bytes are represented
and the linked Next contract holds. -/
theorem returns_of_next (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (bytes : List UInt8) (ready : List UInt8 → Memory → Prop) (keep : Memory → Prop)
    (mapped : Mapped btcdAMD64ScanBase btcdAMD64Scan m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (low : r 46 = 0) (high : r 47 = 0)
    (safe : DisjointRead (frame (r 4)) 120 btcdAMD64ScanBase btcdAMD64Scan.size)
    (init : ready bytes (initMemory r m))
    (next : NextReturns (frame (r 4)) (readLE m (r 4) 8) (r 5) (r 14) fs ready keep) :
    Finishes ⟨btcdAMD64ScanBase, r, f, m, fs⟩
      (Returned (frame (r 4)) (readLE m (r 4) 8) (r 5) (r 14) fs keep (found bytes)) := by
  x86_block mapped
  simp only [zeroAdd]
  have ne : r 4 ≠ readLE m (r 14 + 16) 8 := by
    intro h
    rw [h] at stack
    exact Nat.lt_irrefl _ stack
  simp only [decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt stack)), Bool.false_or,
    beq_iff_eq, ite_eq_right ne]
  x86_block mapped
  have pushed : Mapped btcdAMD64ScanBase btcdAMD64Scan (storeLE 8 m (r 4 - 8) (r 5)) := by
    have step := mapped_store (off := 96) (n := 8) (v := r 5) safe (by decide) mapped
    rw [frame, BitVec.sub_add_cancel] at step
    exact step
  x86_block pushed
  simp only [zeroAdd]
  rw [← frame]
  initialize safe
  change r (16 + 2 * 15) = 0 at low
  change r (17 + 2 * 15) = 0 at high
  iterate 6 clearPair safe low high
  iterate 4
    simp only [zeroAdd]
    initialize safe
  apply loop_of_next _ _ _ _ _ ready keep next bytes _ _ _ _ _ _ _ _ _ _
  · assumption
  · rfl
  · rfl
  · rfl
  · exact low
  · exact high
  · exact init

end BtcLean.Impl.ISA.X86.Scan
