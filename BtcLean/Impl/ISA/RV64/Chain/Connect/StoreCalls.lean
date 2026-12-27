import BtcLean.Impl.ISA.RV64.Chain.Connect.BestCalls
import BtcLean.Impl.ISA.RV64.Chain.Connect.UndoVector
import BtcLean.Impl.ISA.RV64.Chain.EntryInsert
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.FreshState

/-!
# The functions of the block manager for the undo data and for the index entry

`ConnectBlock` writes the undo data to a file and notes that the entry of the block has changed. The
files, the table of files and the set of changed entries belong to the block manager. The proofs of
`ConnectBlock` treat what the manager keeps in memory as a part of the coin view: the ranges of the
view include it.

Checked claims: none, this module has definitions only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {V : CoinView p H}

/-- The linked address of `BlockManager::WriteUndoDataForBlock`. -/
def coreRV64WriteUndoBase : Word := 0x129eb2#64

/-- What a function of the manager may change: its stack, the state for the verdict, and the place
of the undo data with the status in the entry. -/
abbrev undoParts (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 65536#64, 65536), (r 12, 72), (r 13 + 84#64, 8)]

/-- From the memory `m₀` on, `WriteUndoDataForBlock` writes the undo data at A1 to a file. The
manager is at `M`, and the entry of the block is at `E`. If the write fails, the function returns
zero, and the state at A2 has an error, which is the mode 2. The write can only fail if `fails`
holds, so a caller that takes `False` for it assumes that each write succeeds. The function may
use 64 KiB of the stack. -/
def WritesUndo (V : CoinView p H) (lib : Library) (m₀ : Memory) (M E : Word) (fails : Prop) :
    Prop :=
  ∀ {r a room rows v coins F m}, Frozen p m₀ m → (r 1).toNat % 2 = 0 → r 10 = M → r 13 = E →
    Owned p.readable p.writable 16 (r 2 - 65536#64, 65536) →
    Owned p.readable p.writable 4 (r 13 + 84#64, 8) →
    (∀ q ∈ undoParts r, H.Owned m q.1 q.2 ∧ ∀ f ∈ F, Apart f q) →
    (undoParts r).Pairwise Apart → FreshState p H (r 12) m →
    UndoVector p H (r 11) a room rows m →
    (∀ g ∈ (r 11, 24) :: (a, 24 * room) :: undoOwn rows, ∀ q ∈ F ++ undoParts r, Apart q g) →
    V.holds v coins F m → (∃ k, V.room v m (k + V.cost)) →
    Leads p lib ⟨coreRV64WriteUndoBase, r, m⟩ (Handed H ⟨coreRV64WriteUndoBase, r, m⟩
      (F ++ undoParts r) fun q heap =>
        Through H (V.room v) F (undoParts r) V.cost m heap ∧
          (∃ F', Spread H m F F' ∧ V.holds v coins F' heap) ∧
            (q 10 = 1#64 ∧ FreshState p H (r 12) heap ∨
              fails ∧ q 10 = 0#64 ∧ readLE heap (r 12) 4 = 2#64))

/-- From the memory `m₀` on, `set::insert` adds the address `E` to the set of changed entries of
the manager at `M`. The address is at A1. -/
def MarksEntry (V : CoinView p H) (lib : Library) (m₀ : Memory) (M E : Word) : Prop :=
  ∀ {r v coins F m}, Frozen p m₀ m → (r 1).toNat % 2 = 0 → r 10 = M + 120#64 →
    Owned p.readable p.writable 16 (r 2 - 4272#64, 4272) →
    H.Owned m (r 2 - 4272#64) 4272 → (∀ f ∈ F, Apart f (r 2 - 4272#64, 4272)) →
    Shown p.readable 8 (r 11, 8) → H.Owned m (r 11) 8 → readLE m (r 11) 8 = E →
    (∀ q ∈ F ++ [(r 2 - 4272#64, 4272)], Apart q (r 11, 8)) →
    V.holds v coins F m → (∃ k, V.room v m (k + V.cost)) →
    Leads p lib ⟨coreRV64EntryInsertBase, r, m⟩ (Handed H ⟨coreRV64EntryInsertBase, r, m⟩
      (F ++ [(r 2 - 4272#64, 4272)]) fun _ heap =>
        Through H (V.room v) F [(r 2 - 4272#64, 4272)] V.cost m heap ∧
          ∃ F', Spread H m F F' ∧ V.holds v coins F' heap)

/-- The functions at the end of `ConnectBlock` that store something for the next start of the node.
The manager of the blocks is at `M`, and the entry of the block is at `E`. The write of the undo
data can only fail if `fails` holds. -/
structure StoreTools (B : BestView V) (lib : Library) (M E : Word) (m : Memory)
    (fails : Prop := True) : Prop where
  /-- The write of the undo data. -/
  undo : WritesUndo V lib m M E fails
  /-- The set of changed entries. -/
  marks : MarksEntry V lib m M E
  /-- The best block of the view. -/
  best : SetsBest B lib m

end BtcLean.Impl.ISA.RV64.Chain
