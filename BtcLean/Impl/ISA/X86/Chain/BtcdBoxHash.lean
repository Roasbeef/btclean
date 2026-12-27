import BtcLean.Impl.ISA.BlockImages.BtcdCoinsAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdTxHash
import BtcLean.Impl.ISA.X86.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxCache
import BtcLean.Impl.ISA.X86.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.Narrow
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall
import BtcLean.Impl.ISA.RV64.Chain.Go.Stay

/-!
  # The hash of a block in btcd on x86-64

  The method Hash of btcutil.Block returns the cached hash if there is one. Otherwise
  it computes the hash from the header and stores a pointer to it.

  Checked claims:
  * `leads_boxHash`: the result points to the hash, and the cache is still right.
  * `leads_callBoxHash`: a call of this method.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation Cached Fresh Given Pool)
open BtcLean.Impl.ISA.RV64.Chain (Within flag)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {b : BtcLean.Block}
  {vs : List (Word × Nat)}
  {g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The method without a cached hash. -/
theorem leads_boxHash_new (rt : Runtime G) (hashes : HashLibrary G)
    (code : Linked G.p BtcdCoinsAMD64.image m)
    (types : BtcdTypes S)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0 + 56#64, 8)] [] (G.deep + 136) (2 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (cell : Owned (reads G.p) (writes G.p) 8 (r 0 + 56#64, 8)) (at_ : BlockBoxAt G S (r 0) b)
    (none : readLE m (r 0 + 56#64) 8 = 0#64) :
    Leads G.p G.lib ⟨btcdAMD64BlockBoxHashBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64BlockBoxHashBase, r, g, m, fs⟩ [(r 4 + 8#64, 8), (r 0 + 56#64, 8)]
        (2 * G.fee) (NewHash G m (r 0 + 56#64) b.header.hash)) := by
  have own : Within S.I (0xa0a820#64, 48) := types.hash.own
  have size : readLE S.start 0xa0a820#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have flag := rt.flag
  have shown := at_.shown
  have mine := at_.own
  have shown' := at_.msg.shown
  have mine' := at_.msg.own
  have head := at_.msg.header
  xgo_start 136
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with q heap ⟨new, obj, _⟩
  xgo_run
  xgo_call hashes.headerHash _ _ _ _ _ b.header with u heap hash
  · simp only [readMemory]
    decide
  · simpa only [readMemory] using head
  have len : b.header.hash.bytes.length = 32 := b.header.hash.length_val
  change Symbolic.Bytes _ _ b.header.hash.bytes at hash
  xgo_run 96
  go_copy heap
  replace hash := hash.copy len.le copy
  xgo_run 178
  go_copy heap
  replace hash := hash.copy len.le copy
  xgo_run 260
  go_copy heap
  replace hash := hash.copy len.le copy
  xgo_run
  xgo_meet 0x2b7604 [5 ↦ r 0, 10 ↦ q 0] with v heap
  xgo_run
  xgo_return
  have out : v 0 = q 0 := by with_reducible assumption
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [↓readPut, out] using made _ (by simp)
  · simpa only [↓readPut, out] using obj
  · simp only [↓readPut, readMemory]
  · simpa only [↓readPut, out] using hash.same len (by region)

set_option maxRecDepth 65536 in
/-- With a cached hash the method changes nothing. -/
theorem leads_boxHash_old (code : Linked G.p BtcdCoinsAMD64.image m)
    (ready : Ready G S r m [] [(r 0 + 56#64, 8)] (G.deep + 136) 0)
    (shown : Shown (reads G.p) 8 (r 0 + 56#64, 8)) (some : readLE m (r 0 + 56#64) 8 ≠ 0#64) :
    Leads G.p G.lib ⟨btcdAMD64BlockBoxHashBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64BlockBoxHashBase, r, g, m, fs⟩ [] 0 fun q _ =>
        q 0 = readLE m (r 0 + 56#64) 8) := by
  xgo_start 136
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  xgo_return

/-- The cache of the block at `a` with the hash `h`. The cached value is in the ranges `vs`. -/
structure BoxHashAt (G : Program) (m : Memory) (a : Word) (h : Hash256)
    (vs : List (Word × Nat)) : Prop where
  /-- The pointer can be written. -/
  cell : Owned (reads G.p) (writes G.p) 8 (a + 56#64, 8)
  /-- The pointer is nil or right. -/
  cached : Cached G.base m vs (a + 56#64) h.bytes
  /-- The value does not meet the pointer. -/
  clear : Away (a + 56#64, 8) vs

/-- The cache stays while its memory does. -/
theorem BoxHashAt.same {a : Word} {h : Hash256} {heap : Memory} (at_ : BoxHashAt G m a h vs)
    (same : ∀ s ∈ (a + 56#64, 8) :: vs, Same s m heap) : BoxHashAt G heap a h vs :=
  { at_ with
    cached := at_.cached.same ((same _ (.head _)).read (.head (by decide))) (fun _ => id)
      fun s mem => same s (.tail _ mem) }

/-- The method returns the hash of the block. It may fill the cache. -/
theorem leads_boxHash (rt : Runtime G) (hashes : HashLibrary G)
    (code : Linked G.p BtcdCoinsAMD64.image m)
    (types : BtcdTypes S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] ((r 0 + 56#64, 8) :: vs) (G.deep + 136) (2 * G.fee))
    (able : ∀ s ∈ (r 0 + 56#64, 8) :: vs, Able G.base S s)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8)) (at_ : BlockBoxAt G S (r 0) b)
    (cache : BoxHashAt G m (r 0) b.header.hash vs) :
    Leads G.p G.lib ⟨btcdAMD64BlockBoxHashBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64BlockBoxHashBase, r, g, m, fs⟩ ([(r 4 + 8#64, 8)] ++ ((r 0 + 56#64, 8) :: vs))
        (2 * G.fee) fun q heap => ∃ more, BoxHashAt G heap (r 0) b.header.hash (vs ++ more) ∧
          (∀ s ∈ (r 0 + 56#64, 8) :: (vs ++ more), Fresh G.base m heap ((r 0 + 56#64, 8) :: vs) s) ∧
          (q 0, 32) ∈ vs ++ more ∧
          Shown (reads G.p) 1 (q 0, 32) ∧ Symbolic.Bytes heap (q 0) b.header.hash.bytes) := by
  have length : b.header.hash.bytes.length = 32 := b.header.hash.length_val
  have first : Away (r 4 + 8#64, 8) ((r 0 + 56#64, 8) :: vs) := ready.separate.1
  have here : Ready G S r m [(r 4 + 8#64, 8), (r 0 + 56#64, 8)] vs (G.deep + 136)
      (2 * G.fee) := { ready with
    able := List.forall_mem_cons.mpr ⟨ready.able _ (.head _), by simpa using able _ (.head _)⟩
    held := List.forall_mem_cons.mpr ⟨ready.held _ (.head _), by
      simpa using ready.shown _ (.head _)⟩
    shown := fun s one => ready.shown s (.tail _ one)
    separate := ⟨away_cons (first _ (.head _)) fun s one => first s (.tail _ one), cache.clear,
      trivial⟩ }
  have inner : Covered [(r 4 + 8#64, 8), (r 0 + 56#64, 8)]
      ([(r 4 + 8#64, 8)] ++ ((r 0 + 56#64, 8) :: vs)) := by
    simp only [Covered, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨⟨_, .head _, .refl⟩, _, .tail _ (.head _), .refl⟩
  rcases cache.cached with none | ⟨some, mem, shown, value⟩
  · refine (leads_boxHash_new rt hashes code types (here.less
      (fun s one => ⟨s, one, .refl⟩) (fun _ mem => nomatch mem)
      ⟨away_cons (first _ (.head _)) away_nil, away_nil, trivial⟩ le_rfl le_rfl) spill cache.cell
      at_ none).mono fun t back => ?_
    have through (s : Word × Nat) (one : s ∈ vs) : Same s m t.mem := fun x hit =>
      back.kept x (here.shown s one x hit) (outside_iff.mpr fun q two other =>
        here.separate.away q two s one x other hit)
    obtain ⟨new, obj, at_, value⟩ := back.out
    have shown : Shown (reads G.p) 1 (t.regs 10, 32) := ⟨Nat.mod_one _, obj.read⟩
    have made : (t.regs 10, b.header.hash.bytes.length) ∈ vs ++ [(t.regs 10, 32)] := by
      rw [length]
      exact List.mem_append_right _ (.head _)
    refine { back with
      kept := fun x safe off => back.kept x safe (outside_iff.mpr fun s one hit => by
        obtain ⟨q, two, part⟩ := inner s one
        exact outside_iff.mp off q two (part x hit))
      out := ⟨[(t.regs 10, 32)], ⟨cache.cell, .new at_ (new.ne_zero (by decide)) made
        (length ▸ shown) value, fun s one => ?_⟩, fun s one => ?_, length ▸ made, shown, value⟩ }
    · refine (List.mem_append.mp one).elim (cache.clear s) fun one x hit other => ?_
      rw [List.mem_singleton.mp one] at other
      obtain ⟨_, bad, _⟩ := (new x other).2.2.2 (ready.shown _ (.head _) x hit).live
      exact nomatch bad
    · rw [← List.cons_append] at one
      refine (List.mem_append.mp one).elim (back.stay able ready.shown s) fun one => ?_
      rw [List.mem_singleton.mp one]
      exact Fresh.more new (by simp)
  · rw [length] at mem shown
    refine (leads_boxHash_old code (ready.less (fun _ mem => nomatch mem)
      (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩) trivial le_rfl
      (Nat.zero_le _)) cache.cell.toShown some).mono fun t back => ?_
    have all (s : Word × Nat) (one : s ∈ (r 0 + 56#64, 8) :: vs) : Same s m t.mem :=
      fun x hit => back.kept x (ready.shown s one x hit) (fun _ mem => nomatch mem)
    have eq : t.regs 10 = readLE m (r 0 + 56#64) 8 := back.out
    refine { back with
      room := back.room.trans (Nat.add_le_add_left (Nat.zero_le _) _)
      kept := fun x safe _ => back.kept x safe fun _ mem => nomatch mem
      out := ⟨[], ?_, ?_, ?_, ?_, ?_⟩ }
    · rw [List.append_nil]
      exact cache.same all
    · rw [List.append_nil]
      exact back.stay able ready.shown
    · rw [List.append_nil, eq]
      exact mem
    · exact eq ▸ shown
    · rw [eq]
      exact value.same length (all _ (.tail _ mem))

variable {A : Activation} {sp a : Word} {depth k : Nat} {w l new ks : List (Word × Nat)}
  {m' : Memory} {post : State → Prop}

/-- A call of the method Hash for the block at `a`. The ranges `ks` stay as they are. -/
theorem leads_callBoxHash (rt : Runtime G) (hashes : HashLibrary G) (types : BtcdTypes S)
    (now : Now G S A sp depth w l new k m) (pool : Pool G.base S A sp l ((a + 56#64, 8) :: vs) m)
    (other : Pool G.base S A sp l ks m) (far : ∀ s ∈ (a + 56#64, 8) :: vs, Away s ks)
    (: Linked G.p BtcdJumpsAMD64.image m') (code : Linked G.p BtcdCoinsAMD64.image m')
    (at_ : BlockBoxAt G S a b) (cache : BoxHashAt G m' a b.header.hash vs) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread) (at10 : r 0 = a)
    (deep : G.deep + 136 ≤ depth) (sub : Covered [(sp + 8#64, 8)] w)
    (use : Covered [(sp + 8#64, 8)] l) (inner : Covered w l) (cheap : 2 * G.fee ≤ k)
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 8))
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - 2 * G.fee) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 8)] m' heap →
      Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ more,
        BoxHashAt G heap a b.header.hash (vs ++ more) ∧
        (Pool G.base S A sp l ((a + 56#64, 8) :: (vs ++ more)) heap ∧
          (∀ s ∈ (a + 56#64, 8) :: (vs ++ more), Away s ks) ∧
          ∀ s ∈ (a + 56#64, 8) :: (vs ++ more),
            Fresh G.base A.mem heap ((a + 56#64, 8) :: vs) s) ∧
        (q 0, 32) ∈ vs ++ more) ∧ Shown (reads G.p) 1 (q 0, 32) ∧
        Symbolic.Bytes heap (q 0) b.header.hash.bytes → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64BlockBoxHashBase, r, g, m', fs⟩ post := by
  subst top at10
  have ready := ready_pool now (qs := []) pool stores link high clear forward low_zero high_zero rfl
    thread sub use
    (fun _ mem => nomatch mem) deep cheap ⟨away_nil, trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 8)]) now pool other far
    (leads_boxHash rt hashes code types ready pool.able spill at_ cache) stores rfl
    sub use inner cheap fun q g heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, other, bytes, more, cache, fresh, mem, shown, value⟩ := out
  exact next q g heap top same forward was after still spares ⟨other, bytes,
    ⟨more, cache, renew _ fresh, mem⟩, shown, value⟩ frozen

end BtcLean.Impl.ISA.X86.Chain
