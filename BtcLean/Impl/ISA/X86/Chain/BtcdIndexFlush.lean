import BtcLean.Impl.ISA.RV64.Chain.BtcdTxMap
import BtcLean.Impl.ISA.X86.Chain.BtcdFlushEnds
import BtcLean.Impl.ISA.X86.Chain.BtcdIndexScan
import BtcLean.Impl.ISA.X86.Chain.Go.Database

/-!
  # Saving btcd's block index on x86-64

  Checked claims:
  * `leads_indexFlush`: `flushToDB` saves the new nodes. It uses the database only
    if one of them has its block data, so headers alone cannot fail here.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Constant Given IndexView Nodes)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (LockAt zeros_of_words)
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {u r : Nat → Word} {m start : Memory}
  {g g₀ : Flags} {fs d f : Word} {hs : List (Word × Nat)} {K : Finset Word} {e : Nat}

set_option maxRecDepth 65536 in
/-- Some node has its block data, so the function opens a transaction. -/
theorem leads_flushUpdate (rt : Runtime G) (lib : IndexLibrary G V) (db : Database G V S (u 0) f)
    (type : Constant S btcdAMD64FlushClosureTypeBase btcdAMD64FlushClosureType)
    (st : FlushState G V S u start hs d K e r m) (cheap : 3 * G.fee ≤ e) (nodes : Nodes G.base S K)
    (data : ∃ x ∈ K, readLE S.start (x + 112#64) 1 &&& 1#64 ≠ 0#64) :
    FlushEnds G V S u g₀ start fs hs K 0x7a3425#64 r g m := by
  obtain ⟨ready, mid, now, pool, marks, set, taken, arg, spot, locks, code, spill, lock, dirty⟩ := st
  unfold FlushEnds
  xgo_resume 152
  delta flushRanges flushHeld at now pool
  have ready₀ := ready
  have ⟨dbShown, dbOwn, tableShown, tableOwn, method, canon, _⟩ := db
  have size : readLE S.start 0xa1d120#64 8 = 16#64 := type.read 0 8 16 (by decide)
  have shape : Within S.I (0xa1d120#64, 48) := type.own
  have barrier := rt.flag
  xgo_run
  have live := (pool.stores
    (m' := Btcd.RiscV.storeLE 8 m (u 4 + 18446744073709551456#64) 0x7a3431#64) now.able
      (by region)).live
  xgo_keep pool rt.newObject _ _ _ _ _ 16 8 with q heap ⟨fresh, object, zeros⟩
  replace pool := pool.cons fresh live
  replace marks := lib.marks_same marks bytes
  clear live bytes zeros
  xgo_run
  xgo_meet_keep pool 0x7a345e [0, 1 ↦ u 0] with v heap
  replace marks := lib.marks_same marks bytes
  clear bytes
  xgo_run
  refine leads_update db now pool ?_ ?_ ?_ ?_ ?_ nodes ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?onward
  case refine_5 =>
    simp only [readMemory]
    refine lib.marks_same marks (pool.same
      (w := [(q 0, 16), (u 4 + 18446744073709551456#64, 160)]) ?_ ?_) <;> xgo_side
  case onward =>
    xgo_next x heap ⟨pool, bytes, works⟩
    replace marks := lib.marks_same marks bytes
    replace taken := taken.same (m' := heap) (by region)
    xgo_run
    have st : FlushState G V S u start hs d K (e - G.fee - G.fee) x _ :=
      ⟨ready₀, ?_, (now.stores ?_).less ?_ ?_ ?_ le_rfl le_rfl, (pool.less ?_).stores now.able ?_,
        lib.marks_same marks (pool.same (w := [(u 4 + 18446744073709551488#64, 16)]) ?_ ?_), ?_,
        taken.same ?_, ?_, ?_, locks, code, spill, lock, dirty⟩
    · refine leads_branch (fun fine => ?_) (fun error => ?_)
      · exact leads_flushSaved rt lib st (by omega) (by simpa only [readMemory] using fine)
      · exact leads_flushFailed lib st (by simpa only [readMemory] using error)
          (works error) data
    · xgo_midway
    all_goals first | region | simp only [readMemory]
  all_goals xgo_side
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- `flushToDB` saves the new nodes and empties their set. -/
theorem leads_indexFlush (rt : Runtime G) (lib : IndexLibrary G V) (db : Database G V S (r 0) f)
    (type : Constant S btcdAMD64FlushClosureTypeBase btcdAMD64FlushClosureType)
    (locks : Linked G.p BtcdLockAMD64.image m) (code : Linked G.p BtcdIndexAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0 + 24#64, 24), (r 0 + 56#64, 8)] hs
      (G.deep + 56 + 160) (3 * G.fee)) (able : ∀ s ∈ hs, Able G.base S s)
    (apart : ∀ s ∈ hs, Away s [(r 4, 8)])
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (lock : Owned (reads G.p) (writes G.p) 8 (r 0 + 24#64, 24))
    (dirty : Owned (reads G.p) (writes G.p) 8 (r 0 + 56#64, 8))
    (free : LockAt m (r 0 + 24#64) 0#64 0#64 0#64) (set : readLE m (r 0 + 56#64) 8 = d)
    (marks : V.marks m d hs K) (nodes : Nodes G.base S K) :
    Leads G.p G.lib ⟨btcdAMD64IndexFlushBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64IndexFlushBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 8), (r 0 + 24#64, 24), (r 0 + 56#64, 8)] ++ hs) (3 * G.fee)
        (Flushed G V S r m hs K)) := by
  have pool := ready.pool (l := []) able apart (n := 160) (by omega) rfl
  have ready' := ready.known (l := [])
  clear ready able
  have ready₀ := ready'
  have dbShown := db.shown
  obtain ⟨some, count, own, zero⟩ := lib.count marks
  xgo_start 152
  replace now := now.widen (hs := hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  xgo_keep pool leads_writeLock locks with q heap taken
  · exact free.same (by region)
  replace marks := lib.marks_same marks bytes
  have first : readLE heap d 8 = 0#64 ↔ K = ∅ := (lib.count marks).2.2.2
  clear zero bytes
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  by_cases empty : K = ∅
  · subst empty
    rw [ite_eq_left (first.mpr rfl)]
    refine leads_flushEmpty lib (e := 3 * G.fee - 0) (d := d) ⟨ready₀, ?_, now, pool, marks, ?_,
      taken, ?_, ?_, locks, code, spill, lock, dirty⟩
    · xgo_midway
    all_goals simp only [↓readPut, readMemory]
  rw [ite_eq_right (first.not.mpr empty)]
  xgo_run
  refine leads_start lib now pool (hs := hs) (K := K) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?onward
  case refine_1 =>
    simp only [↓readPut]
    refine lib.marks_same marks (pool.same (w := [(r 4 + 18446744073709551456#64, 160)]) ?_ ?_) <;>
      xgo_side
  case refine_17 =>
    simp only [↓readPut]
    refine zeros_of_words (n := 12) rfl fun i lt => ?_
    interval_cases i <;> simp only [Nat.reduceMul, BitVec.add_zero, readMemory]
  case onward =>
    clear pool
    xgo_next x heap ⟨pool, bytes, todo, inside, visits⟩
    replace marks := lib.marks_same marks bytes
    replace taken := taken.same (m' := heap) (by region)
    clear bytes
    xgo_run 171
    have mid : Midway G 152 r m x heap := by xgo_midway
    refine (((leads_flushScan (u := r) lib code ready₀ mid now pool visits (fun y mem => by
        obtain ⟨own, h, l, chain⟩ := nodes y (inside y mem)
        have node : Shown (reads G.p) _ _ := chain.1.shown
        exact ⟨by region, own⟩))).frozen G.keep).bind ?_
    clear now pool visits mid
    rintro ⟨at_, y, w, last, seg⟩ ⟨⟨tls, mid, now, spares, pool, bytes, ends⟩, frozen⟩
    dsimp only at tls mid now spares pool bytes ends frozen
    subst tls
    x_transport frozen
    have st : FlushState G V S r m hs d K (3 * G.fee) y last :=
      ⟨ready₀, mid, now, pool, lib.marks_same marks bytes, ?_, taken.same ?_, ?_, ?_, locks, code,
        spill, lock, dirty⟩
    · rcases ends with ⟨rfl, z, mem, data⟩ | ⟨rfl, -⟩
      · exact leads_flushUpdate rt lib db type st le_rfl nodes ⟨z, inside z mem, data⟩
      · exact leads_flushNone rt lib st (by omega)
    all_goals first | region | simp only [readMemory]
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
