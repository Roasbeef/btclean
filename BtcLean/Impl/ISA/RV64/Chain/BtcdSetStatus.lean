import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdLock
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexCall
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet

/-!
  # Changing the status of a block in btcd's block index

  Checked claims:
  * `leads_indexSetStatus`: `SetStatusFlags` sets bits in the status byte of a
    node. It notes that the database does not have the node yet.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {d : Word} {hs : List (Word × Nat)} {K : Finset Word}

set_option maxRecDepth 65536 in
/-- `SetStatusFlags` sets the bits of X12 in the status of the node at X11. It adds
the node to the set at `d`, which may get new ranges. -/
theorem leads_indexSetStatus (lib : IndexLibrary G V)
    (locks : Linked G.p BtcdLockRV64.image m) (code : Linked G.p BtcdIndexRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (r 10 + 24#64, 24), (r 11 + 112#64, 1)]
      ([(r 10 + 56#64, 8)] ++ hs) (G.deep + 48 + 40) (V.total K.card))
    (able : ∀ s ∈ hs, Able G S s) (apart : ∀ s ∈ hs, Away s [(r 10 + 56#64, 8)])
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (obj : Shown G.p.readable 8 (r 10, 64))
    (lock : Owned G.p.readable G.p.writable 8 (r 10 + 24#64, 24))
    (free : LockAt m (r 10 + 24#64) 0#64 0#64 0#64)
    (set : readLE m (r 10 + 56#64) 8 = d) (marks : V.marks m d hs K)
    (byte : Owned G.p.readable G.p.writable 1 (r 11 + 112#64, 1)) :
    Leads G.p G.lib ⟨btcdRV64IndexSetStatusBase, r, m⟩
      (Returned G ⟨btcdRV64IndexSetStatusBase, r, m⟩
        ([(r 2 + 8#64, 24), (r 10 + 24#64, 24), (r 11 + 112#64, 1)] ++ hs) (V.total K.card)
        fun _ heap => LockAt heap (r 10 + 24#64) 0#64 0#64 0#64 ∧
          readLE heap (r 11 + 112#64) 1 = (readLE m (r 11 + 112#64) 1 ||| r 12) &&& 0xff#64 ∧
          ∃ hs', V.marks heap d hs' (insert (r 11) K) ∧ ∀ s ∈ hs', Fresh G m heap hs s) := by
  have pool := ready.pool able apart (n := 40) (by omega) rfl
  have ready' := ready.known
  clear ready able apart
  go_start 40
  replace now := now.widen (hs := hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run
  go_keep pool leads_writeLock locks with q heap taken
  · exact free.same (by region)
  replace marks := lib.marks_same marks bytes
  clear bytes
  go_run
  refine leads_mark lib now pool (ks := []) .nil (fun _ _ _ mem => (nomatch mem)) (K := K)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_1 =>
    refine lib.marks_same marks (pool.same
      (w := [(r 2 + 18446744073709551576#64, 40), (r 11 + 112#64, 1)]) ?_ ?_) <;> go_side
  case refine_12 =>
    clear marks
    go_next v heap ⟨-, -, elem, hs', ⟨own, near, freshes⟩, marks⟩
    replace taken := taken.same (m' := heap) (by region)
    go_run
    go_keep own leads_writeUnlock locks with x heap free
    go_run
    go_return
    refine ⟨free, ?_, hs', lib.marks_same marks bytes,
      fun s mem => (freshes s mem).last (own.held s mem)⟩
    simp only [readMemory]
    generalize readLE m (r 11 + 112#64) 1 = x, r 12 = y
    bv_decide
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
