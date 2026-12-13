import BtcLean.Impl.ISA.Initial
import BtcLean.Impl.ISA.X86.Scan
import BtcLean.Impl.ISA.Frame

/-!
  # Entry to the linked x86-64 OP_SUCCESS scanner

  Execute the stack check, frame setup and tokenizer initialization from
  the linked bytes. Prove after each store that the next block remains mapped.

  Checked claims:
  * Initialization preserves disjoint reads and the caller's saved
    words and sets up the first token read at script byte zero.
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

open BtcLean.Impl.Btcd.RiscV (readLE_store32)
open BtcLean.Impl.ISA.Tokenizer

/-- The scanner initializes the script slice and error fields, clears the
cursor and sets the opcode ordinal to minus one. -/
theorem fresh (r : Nat → Word) (m : Memory) :
    Fresh (initMemory r m) (frame (r 4) + 8) (r 0) (r 3) (r 1) := by
  unfold Fresh initMemory setSlice
  simp (disch := decide) only [List.foldl_cons, List.foldl_nil, BitVec.add_assoc,
    store64, DisjointRead.read_field, read_eight, readLE_store32, true_and,
    show (8 : Word) + 8 = 16 by decide,
    show (8 : Word) + 16 = 24 by decide,
    show (8 : Word) + 28 = 36 by decide,
    show (8 : Word) + 32 = 40 by decide,
    show (8 : Word) + 72 = 80 by decide,
    show (8 : Word) + 80 = 88 by decide]
  refine ⟨?_, rfl, trivial⟩
  rw [show frame (r 4) + 36 = frame (r 4) + 32 + 4 by rw [BitVec.add_assoc]; rfl]
  exact high_zero _ _

/-- Initialization preserves every read outside the local frame and
the saved argument slot. -/
theorem framed (r : Nat → Word) (m : Memory) :
    Framed m (initMemory r m) (frame (r 4)) 120 := by
  unfold initMemory setSlice
  simp only [List.foldl_cons, List.foldl_nil, store64]
  iterate 17
    apply Framed.write
    · decide
  have saved := Framed.write (m := m) (heap := m) (sp := frame (r 4)) (size := 120)
    (width := 8) (v := r 5) (off := 96) (by decide) (fun _ _ _ => rfl)
  rw [frame, BitVec.sub_add_cancel] at saved
  exact saved

/-- Initialization saves the caller's base pointer and leaves its
return address in place. -/
theorem saved_caller (r : Nat → Word) (m : Memory) :
    readLE (initMemory r m) (frame (r 4) + 96) 8 = r 5 ∧
    readLE (initMemory r m) (frame (r 4) + 104) 8 = readLE m (r 4) 8 := by
  have addr : frame (r 4) + 96 = r 4 - 8 := by rw [frame, BitVec.sub_add_cancel]
  have ra : frame (r 4) + 104 = r 4 := by unfold frame; bv_decide
  unfold initMemory setSlice
  rw [← addr]
  simp (disch := decide) only [List.foldl_cons, List.foldl_nil, store64,
    DisjointRead.read_field, read_eight, true_and]
  rw [ra]

/-- The scanner's own stores establish the input relation for the first
Next call, including the tables and the original backing bytes. -/
theorem initial_input (r : Nat → Word) (m : Memory)
    (bytes : List UInt8) (cap : Nat)
    (len : r 3 = word bytes.length) (capacity : r 1 = word cap)
    (safe : OutsideTables (frame (r 4)) 120 (r 0) bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (off : DisjointRead (frame (r 4)) 120 btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 0 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase) :
    Input (initMemory r m) (frame (r 4) + 8) (r 0) btcdAMD64Slot
      btcdAMD64OpcodesBase btcdAMD64SuccessBase btcdAMD64Barrier bytes 0 cap := by
  have init := fresh r m
  rw [len, capacity] at init
  exact init.input (framed r m) safe off disabled contents live

private theorem resume {pc fs : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
    {flags : Flags} (valid : Mapped btcdAMD64ScanBase btcdAMD64Scan m)
    (run : Mapped btcdAMD64ScanBase btcdAMD64Scan m → Arrives ⟨pc, r, flags, m, fs⟩ post) :
    Arrives ⟨pc, r, flags, m, fs⟩ post := run valid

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

/-- From entry through initialization and the loop, the scanner returns
the Lean verdict using only the external calls admitted for Next. -/
theorem run_of_next {call : State → State → Prop}
    (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (bytes : List UInt8) (ready : List UInt8 → Memory → Prop) (keep : Memory → Prop)
    (mapped : Mapped btcdAMD64ScanBase btcdAMD64Scan m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (low : r 46 = 0) (high : r 47 = 0)
    (safe : DisjointRead (frame (r 4)) 120 btcdAMD64ScanBase btcdAMD64Scan.size)
    (init : ready bytes (initMemory r m))
    (next : NextWith (Run call) (frame (r 4)) (readLE m (r 4) 8) (r 5) (r 14) fs ready keep) :
    Run call ⟨btcdAMD64ScanBase, r, f, m, fs⟩
      (Returned (frame (r 4)) (readLE m (r 4) 8) (r 5) (r 14) fs keep (found bytes)) := by
  apply via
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
  refine ⟨_, .refl, ?_⟩
  apply loop_with_calls _ _ _ _ _ ready keep next bytes _ _ _ _ _ _ _ _ _ _
  · assumption
  · rfl
  · rfl
  · rfl
  · exact low
  · exact high
  · exact init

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
  apply run_closed.mp
  exact run_of_next r f m fs bytes ready keep mapped stack low high safe init next.run

end BtcLean.Impl.ISA.X86.Scan
