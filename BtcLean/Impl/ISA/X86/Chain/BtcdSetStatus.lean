import BtcLean.Impl.ISA.BlockImages.BtcdIndexAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdLock
import BtcLean.Impl.ISA.X86.Chain.Go.IndexCall
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet

/-!
  # Changing the status of a block in btcd's block index on x86-64

  Checked claims:
  * `leads_indexSetStatus`: `SetStatusFlags` sets bits in the status byte of a
    node. It notes that the database does not have the node yet.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Fresh Given IndexView)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {f : Flags} {fs : Word} {d : Word} {hs : List (Word × Nat)} {K : Finset Word}

set_option maxRecDepth 65536 in
/-- `SetStatusFlags` sets the bits of RCX in the status of the node at RBX. It adds
the node to the set at `d`, which may get new ranges. -/
theorem leads_indexSetStatus (lib : IndexLibrary G V)
    (locks : Linked G.p BtcdLockAMD64.image m) (code : Linked G.p BtcdIndexAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (r 0 + 24#64, 24), (r 3 + 112#64, 1)]
      ([(r 0 + 56#64, 8)] ++ hs) (G.deep + 56 + 48) (V.total K.card))
    (able : ∀ s ∈ hs, Able G.base S s) (apart : ∀ s ∈ hs, Away s [(r 4, 8), (r 0 + 56#64, 8)])
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (obj : Shown (reads G.p) 8 (r 0, 64))
    (lock : Owned (reads G.p) (writes G.p) 8 (r 0 + 24#64, 24))
    (free : LockAt m (r 0 + 24#64) 0#64 0#64 0#64)
    (set : readLE m (r 0 + 56#64) 8 = d) (marks : V.marks m d hs K)
    (byte : Owned (reads G.p) (writes G.p) 1 (r 3 + 112#64, 1)) :
    Leads G.p G.lib ⟨btcdAMD64IndexSetStatusBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64IndexSetStatusBase, r, f, m, fs⟩
        ([(r 4 + 8#64, 24), (r 0 + 24#64, 24), (r 3 + 112#64, 1)] ++ hs) (V.total K.card)
        fun _ heap => LockAt heap (r 0 + 24#64) 0#64 0#64 0#64 ∧
          readLE heap (r 3 + 112#64) 1 = (readLE m (r 3 + 112#64) 1 ||| r 1) &&& 0xff#64 ∧
          ∃ hs', V.marks heap d hs' (insert (r 3) K) ∧ ∀ s ∈ hs', Fresh G.base m heap hs s) := by
  have pool := ready.pool able apart (n := 48) (by omega) rfl
  have ready' := ready.known
  clear ready able apart
  xgo_start 40
  replace now := now.widen (hs := hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  xgo_keep pool leads_writeLock locks with q heap taken
  · exact free.same (by region)
  replace marks := lib.marks_same marks bytes
  clear bytes
  xgo_run
  refine leads_mark lib now pool (ks := []) .nil (fun _ _ _ mem => (nomatch mem)) (K := K)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_1 =>
    refine lib.marks_same marks (pool.same
      (w := [(r 4 + 18446744073709551568#64, 48), (r 3 + 112#64, 1)]) ?_ ?_) <;> xgo_side
  case refine_17 =>
    clear marks
    xgo_next v heap ⟨-, -, elem, hs', ⟨own, near, freshes⟩, marks⟩
    replace taken := taken.same (m' := heap) (by region)
    xgo_run
    xgo_keep own leads_writeUnlock locks with x heap free
    · exact taken.same (by region)
    xgo_run
    xgo_return
    refine ⟨free, ?_, hs', lib.marks_same marks bytes,
      fun s mem => (freshes s mem).last (own.held s mem)⟩
    simp only [readMemory]
    generalize readLE m (r 3 + 112#64) 1 = x, r 1 = y
    bv_decide
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
