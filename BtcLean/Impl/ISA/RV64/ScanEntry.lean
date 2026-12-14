import BtcLean.Impl.ISA.Initial
import BtcLean.Impl.ISA.RV64.Scan
import BtcLean.Impl.ISA.Frame

/-!
  # Entry to the linked RV64 OP_SUCCESS scanner

  Execute the stack check, frame setup and tokenizer initialization from
  the linked bytes. Prove after each store that the next block remains mapped.

  Checked claims:
  * Initialization preserves disjoint reads and the caller's saved
    words and sets up the first token read at script byte zero.
  * With sufficient stack, the scanner returns the Lean result given the
    initial heap relation and the linked Next contract.
-/

namespace BtcLean.Impl.ISA.RV64.Scan

open BtcLean.Impl.Btcd.RiscV BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan

set_option maxRecDepth 8192

private def setSlice (sp : Word) (r : Nat → Word) (m : Memory) : Memory :=
  let data := store64 (store64 (store64 m (sp + 16) (r 10)) (sp + 24) (r 11))
    (sp + 32) (r 12)
  storeLE 4 data (sp + 48) (-1)

/-- The scanner stores a fresh tokenizer, the original slice and ordinal -1. -/
def initMemory (sp : Word) (r : Nat → Word) (m : Memory) : Memory :=
  let saved := store64 (store64 m sp (r 1)) (sp + 112) (r 10)
  let zeroed := [16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96].foldl
    (fun heap off => store64 heap (sp + off) 0) saved
  setSlice sp r zeroed

open BtcLean.Impl.ISA.Tokenizer

/-- The scanner initializes the script slice and error fields, clears the
cursor and sets the opcode ordinal to minus one. -/
theorem fresh (sp : Word) (r : Nat → Word) (m : Memory) :
    Fresh (initMemory sp r m) (sp + 16) (r 10) (r 11) (r 12) := by
  unfold Fresh initMemory setSlice
  simp (disch := decide) only [List.foldl_cons, List.foldl_nil, BitVec.add_assoc,
    store64, DisjointRead.read_field, read_eight, readLE_store32, true_and,
    show (16 : Word) + 8 = 24 by decide,
    show (16 : Word) + 16 = 32 by decide,
    show (16 : Word) + 28 = 44 by decide,
    show (16 : Word) + 32 = 48 by decide,
    show (16 : Word) + 72 = 88 by decide,
    show (16 : Word) + 80 = 96 by decide]
  refine ⟨?_, rfl, trivial⟩
  rw [show sp + 44 = sp + 40 + 4 by rw [BitVec.add_assoc]; rfl]
  exact high_zero _ _

/-- Initialization preserves every read outside the local frame and
the saved argument slot. -/
theorem framed (sp : Word) (r : Nat → Word) (m : Memory) :
    Framed m (initMemory sp r m) sp 120 := by
  unfold initMemory setSlice
  simp only [List.foldl_cons, List.foldl_nil, store64]
  iterate 16
    apply Framed.write
    · decide
  intro a n safe
  exact (show DisjointRead sp 8 a n from fun i hi =>
    le_trans (by decide : 8 ≤ 120) (safe i hi)).read_store _ _

/-- The scanner writes on either side of the incoming stack
pointer without changing the caller's link at that address. -/
theorem incomingLink (sp : Word) (r : Nat → Word) (m : Memory) :
    readLE (initMemory sp r m) (sp + 104) 8 = readLE m (sp + 104) 8 := by
  unfold initMemory setSlice
  simp (disch := decide) only [List.foldl_cons, List.foldl_nil, store64, DisjointRead.read_field]
  have away : DisjointRead (sp + 0#64) 8 (sp + 104) 8 :=
    DisjointRead.atOffsets _ (by decide)
  rw [BitVec.add_zero] at away
  exact away.read_store _ _

/-- The initialized frame still holds the original return address. -/
theorem saved_caller (sp : Word) (r : Nat → Word) (m : Memory) :
    readLE (initMemory sp r m) sp 8 = r 1 := by
  unfold initMemory setSlice
  conv_lhs => arg 2; rw [← show sp + 0 = sp from BitVec.add_zero _]
  simp (disch := decide) only [List.foldl_cons, List.foldl_nil, store64, DisjointRead.read_field]
  rw [show sp + 0 = sp from BitVec.add_zero _]
  exact read_eight ..

/-- The scanner's own stores establish the input relation for the first
Next call, including the tables and the original backing bytes. -/
theorem initial_input (sp : Word) (r : Nat → Word) (m : Memory)
    (bytes : List UInt8) (cap : Nat)
    (len : r 11 = word bytes.length) (capacity : r 12 = word cap)
    (safe : OutsideTables sp 120 (r 10) bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (off : DisjointRead sp 120 btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase) :
    Input (initMemory sp r m) (sp + 16) (r 10) btcdRV64Slot
      btcdRV64OpcodesBase btcdRV64SuccessBase btcdRV64Barrier bytes 0 cap := by
  have init := fresh sp r m
  rw [len, capacity] at init
  exact init.input (framed sp r m) safe off disabled contents live

private theorem resume {pc : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
    (valid : Text.Mapped btcdRV64ScanBase btcdRV64Scan m)
    (run : Text.Mapped btcdRV64ScanBase btcdRV64Scan m → Arrives ⟨pc, r, m⟩ post) :
    Arrives ⟨pc, r, m⟩ post := run valid

local macro "initialize " safe:ident : tactic =>
  `(tactic|
    (apply resume
     · apply mapped_store $safe
       · decide
       · assumption
     intro current
     rv_block current 106))

private theorem enterLoop {call : State → State → Prop} (ra : Word)
    (r : Nat → Word) (m : Memory) (bytes : List UInt8)
    (ready : List UInt8 → Memory → Prop) (keep : Memory → Prop)
    (mapped : Text.Mapped btcdRV64ScanBase btcdRV64Scan m)
    (arg : r 5 = r 2 + 16)
    (safe : DisjointRead (r 2) 120 btcdRV64ScanBase btcdRV64Scan.size)
    (aligned : ra &&& ~~~1 = ra)
    (init : ready bytes (setSlice (r 2) r m))
    (next : NextWith (Run call) (r 2) ra (r 27) ready keep) :
    Run call ⟨btcdRV64ScanBase + 88, r, m⟩ (Returned (r 2) ra (r 27) keep (found bytes)) := by
  apply via
  rv_block mapped
  iterate 4 initialize safe
  refine ⟨_, .refl, ?_⟩
  apply loop_with_calls _ _ _ ready keep aligned next bytes
  · assumption
  · rfl
  · exact arg
  · rfl
  · exact init

/-- From entry through initialization and the loop, the scanner returns
the Lean verdict using only the external calls admitted for Next. -/
theorem run_of_next {call : State → State → Prop}
    (r : Nat → Word) (m : Memory) (bytes : List UInt8)
    (ready : List UInt8 → Memory → Prop) (keep : Memory → Prop)
    (mapped : Text.Mapped btcdRV64ScanBase btcdRV64Scan m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (safe : DisjointRead (r 2 + (-104)) 120 btcdRV64ScanBase btcdRV64Scan.size)
    (aligned : r 1 &&& ~~~1 = r 1)
    (init : ready bytes (initMemory (r 2 + (-104)) r m))
    (next : NextWith (Run call) (r 2 + (-104)) (r 1) (r 27) ready keep) :
    Run call ⟨btcdRV64ScanBase, r, m⟩
      (Returned (r 2 + (-104)) (r 1) (r 27) keep (found bytes)) := by
  apply via
  rv_block mapped
  rw [ite_eq_left (decide_eq_true stack)]
  rv_block mapped
  have prior : Text.Mapped btcdRV64ScanBase btcdRV64Scan (store64 m (r 2 + (-104)) (r 1)) :=
    mapped.afterStore 8 _ (fun i hi => le_trans (by decide : 8 ≤ 120) (safe i hi))
  rv_block prior
  rw [store64_twice]
  generalize r 2 + (-104) = sp at safe init next prior ⊢
  rv_block prior
  iterate 11 initialize safe
  refine ⟨_, .refl, ?_⟩
  apply enterLoop (r 1) _ _ bytes ready keep _ rfl safe aligned _ next
  · apply mapped_store safe
    · decide
    · assumption
  · exact init

/-- From entry with sufficient stack, the scanner returns the OP_SUCCESS
verdict if the initialized heap represents these bytes and each linked
Next call satisfies its return contract. -/
theorem returns_of_next (r : Nat → Word) (m : Memory) (bytes : List UInt8)
    (ready : List UInt8 → Memory → Prop) (keep : Memory → Prop)
    (mapped : Text.Mapped btcdRV64ScanBase btcdRV64Scan m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (safe : DisjointRead (r 2 + (-104)) 120 btcdRV64ScanBase btcdRV64Scan.size)
    (aligned : r 1 &&& ~~~1 = r 1)
    (init : ready bytes (initMemory (r 2 + (-104)) r m))
    (next : NextReturns (r 2 + (-104)) (r 1) (r 27) ready keep) :
    Finishes ⟨btcdRV64ScanBase, r, m⟩
      (Returned (r 2 + (-104)) (r 1) (r 27) keep (found bytes)) := by
  apply run_closed.mp
  exact run_of_next r m bytes ready keep mapped stack safe aligned init next.run

end BtcLean.Impl.ISA.RV64.Scan
