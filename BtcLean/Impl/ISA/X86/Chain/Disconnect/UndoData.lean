import BtcLean.Impl.ISA.X86.Chain.Disconnect.UndoRow
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# The undo data of a block on x86-64

`CBlockUndo` is a vector with one `CTxUndo` for each transaction after the coinbase, and each
`CTxUndo` is a vector of coins. `UndoReadFromDisk` builds these vectors in new blocks of the
heap. `ReadsUndo` states that the function works; the machine code of the function reads a
file, so it is a premise of the proofs.

Checked claims:

* `UndoData.taken`: all blocks of the undo data are in use.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since UndoAt UndoHead Unused)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The undo data whose vector is at `u`. Its block of rows is at `b` and has room for `cap`
rows. -/
structure UndoData (p : Permissions) (H : Heap (UserData p)) (u b : Word) (cap : Nat)
    (rows : List UndoRow) (m : Memory) : Prop where
  /-- The header of the vector. -/
  head : readLE m u 8 = b ∧ readLE m (u + 8#64) 8 = b + BitVec.ofNat 64 (24 * rows.length) ∧
    readLE m (u + 16#64) 8 = b + BitVec.ofNat 64 (24 * cap)
  /-- The rows fit. -/
  fit : rows.length ≤ cap
  /-- There is room for a row. -/
  some : 0 < cap
  /-- The block of the rows. -/
  live : H.block m b (24 * cap)
  /-- It is not at the null address. -/
  nonzero : b ≠ 0#64
  /-- The program may use it. -/
  own : Owned (reads p) (writes p) 8 (b, 24 * cap)
  /-- It does not wrap around the address space. -/
  wrap : b.toNat + 24 * cap < 2 ^ 64
  /-- The header of the vector of each row. -/
  headers : ∀ k, ∀ lt : k < rows.length, UndoHead (b + BitVec.ofNat 64 (24 * k)) rows[k].data
    rows[k].cap rows[k].coins.length m
  /-- The coins of each row. -/
  coins : ∀ row ∈ rows, UndoAt (user p) H row.data row.cap row.coins m
  /-- The blocks are apart from each other. -/
  gaps : (undoDataRanges b cap rows).Pairwise Apart

variable {p : Permissions} {H : Heap (UserData p)} {u b : Word} {cap : Nat} {rows : List UndoRow}
  {m : Memory}

/-- All blocks of the undo data are in use. -/
theorem UndoData.taken (h : UndoData p H u b cap rows m) :
    ∀ g ∈ undoDataRanges b cap rows, H.Owned m g.1 g.2 := by
  intro g mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact Heap.block_owned h.live
  · obtain ⟨row, inside, mem⟩ := List.mem_flatMap.mp mem
    exact (h.coins row inside).taken g mem

/-- The address of `BlockManager::UndoReadFromDisk` in the pinned executable. -/
def coreAMD64UndoReadFromDiskBase : Word := 0x21d8c0

/-- From the memory `m₀` on, `UndoReadFromDisk` reads the undo data of the block index at
`index`. The rows hold the coins `spent`. The function uses `frame` bytes of stack and takes
at most `cost` units of the room of the heap. -/
def ReadsUndo (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word)
    (index : Word) (spent : List (List Coin)) (frame cost : Nat) (m₀ : Memory) : Prop :=
  ∀ {r : Nat → Word} {f : Flags} {m : Memory}, Frozen (user p) m₀ m →
    Canonical (readLE m (r 4) 8) → Forward r →
    Owned (reads p) (writes p) 16 (r 4 - BitVec.ofNat 64 frame, frame) →
    Shown (reads p) 8 (r 4, 8) → H.Owned m (r 4 - BitVec.ofNat 64 frame) (frame + 8) →
    Owned (reads p) (writes p) 8 (r 6, 24) → H.Owned m (r 6) 24 →
    Apart (r 4 - BitVec.ofNat 64 frame, frame + 8) (r 6, 24) →
    (readLE m (r 6) 8 = 0#64 ∧ readLE m (r 6 + 8#64) 8 = 0#64 ∧
      readLE m (r 6 + 16#64) 8 = 0#64) → r 2 = index → (∃ k, H.room m (k + cost)) →
    Leads p lib ⟨coreAMD64UndoReadFromDiskBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64UndoReadFromDiskBase, r, f, m, fs⟩
        [(r 4 - BitVec.ofNat 64 frame, frame), (r 6, 24)] fun q heap =>
        (q 0).setWidth 8 = 1#8 ∧ ∃ b cap rows, rows.map (fun row => row.coins.map Prod.fst) =
            spent ∧ UndoData p H (r 6) b cap rows heap ∧
          (∀ g ∈ undoDataRanges b cap rows, Unused H m g) ∧
          Since H [] [(r 4 - BitVec.ofNat 64 frame, frame), (r 6, 24)] cost m heap)

end BtcLean.Impl.ISA.X86.Chain
