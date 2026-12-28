import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanLoops
import BtcLean.Impl.ISA.RV64.Chain.HoldFrame
import BtcLean.Impl.ISA.RV64.Chain.HoldStart
import BtcLean.Impl.ISA.RV64.Chain.ProcessState

/-!
  # btcd's processOrphans

  The function gets the hash of a block that has just joined the index. It accepts the blocks of the
  orphan pool that wait for that block, and then those that wait for them.

  Checked claims:
  * `leads_orphans`: the function returns, and the caller gets back the best chain and the pool.
    Either it returns no error, or it returns a rule error. If it returns no error, every block
    that has left the pool is in the database, and no block of the pool waits for the new block or
    for a waiting block in the database.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {E : OrphanEntry}
  {d g w : Word} {Z : SetView} {times : Nat → Prop} {u : Nat → Word} {ms os : List (Word × Nat)}
  {s : BestStore} {t : Word} {W : Word → Word} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {k : Nat} {m : Memory}

/-- The ranges of the caller that processOrphans writes. -/
abbrev orphanWrites (u : Nat → Word) (b : Word) (es : List Orphan) : List (Word × Nat) :=
  [(u 2 + 8#64, 24), (b + 240#64, 16), (b + 124#64, 24)] ++ es.map Orphan.field

/-- The place where processOrphans runs. It gets the index, the waiting blocks and the pool. -/
abbrev orphanOpen (u : Nat → Word) (m : Memory) (cost : Nat) (b i v : Word) (es : List Orphan)
    (ms os old : List (Word × Nat)) : HoldSite :=
  holdOpen u m cost b i v (u 2 - 224#64) (orphanWrites u b es) (es.map Orphan.field)
    (ms ++ (es.flatMap Orphan.cells ++ os)) old

/-- The rest of the run may use what is known about the memory. -/
private theorem leads_known {pc : Word} {q : Nat → Word} {heap : Memory} {post : State → Prop}
    (P : Memory → Prop) (holds : P heap) (rest : ∀ m', P m' → Leads G.p G.lib ⟨pc, q, m'⟩ post) :
    Leads G.p G.lib ⟨pc, q, heap⟩ post := rest heap holds

set_option maxRecDepth 65536 in
/-- The whole function. -/
theorem leads_orphans (fixed : OrphanFixed G V C O E d g w Z times u)
    (site : E.site = orphanOpen u m E.site.entry.cost E.site.b E.site.i E.site.v E.waiting ms os
      s.ranges)
    (code : ProcessCode G C O m)
    (ready : Ready G E.inputs u m
      (holdRanges E.site.i E.site.v (orphanWrites u E.site.b E.waiting))
      (ms ++ (E.waiting.flatMap Orphan.cells ++ os) ++ s.ranges) (E.depth + 224) E.site.entry.cost)
    (able : ∀ r ∈ ms ++ (E.waiting.flatMap Orphan.cells ++ os) ++ s.ranges, Able G E.inputs r)
    (off : Off G (E.site.v, 32))
    (clear : ∀ r ∈ ms ++ (E.waiting.flatMap Orphan.cells ++ os), Away r s.ranges)
    (offs : ∀ r ∈ ms ++ (E.waiting.flatMap Orphan.cells ++ os), Off G r)
    (index : BestIndex G V E.inputs m E.site.i E.site.v s t (C.after E.coins.chain).headers W)
    (held : C.holds E.inputs m E.site.b s.coins E.coins)
    (blocks : BlocksAt G V C E.inputs m E.site.b E.site.i E.site.v s t E.coins W f T ms k)
    (pool : O.holds E.inputs m E.site.b os E.pool)
    (listed : ∀ K x B, E.pool K = some (x, B) →
      ∃ o ∈ E.waiting, o.x = x ∧ o.block = B ∧ B.header.hash = K)
    (waiting : ∀ o ∈ E.waiting, OrphanReady G C E.inputs m E.site.b E.coins.stored o)
    (far : ∀ r ∈ ms, Away r (E.waiting.flatMap Orphan.cells ++ os))
    (far' : ∀ o ∈ E.waiting, ∀ r ∈ o.cells, Away r os)
    (apart : E.waiting.Pairwise fun a d => (∀ r ∈ a.cells, Away r d.cells) ∧
      a.block.header.hash ≠ d.block.header.hash)
    (headers : ∀ o ∈ E.waiting, ∀ h l, T o.block.header.hash = h :: l → h = o.block.header)
    (count : E.coins.count ≤ E.count) (size : k ≤ E.nodes) (clean : s.dirty = ∅)
    (short : E.coins.chain.length < 2 ^ 27)
    (taken : LockAt m (E.site.b + 124#64) 1#64 0xc0000000#64 0#64)
    (stored : E.coins.stored E.hash ≠ none) (text : Text G E.inputs (u 11) E.hash.bytes)
    (a₀ : u 10 = E.site.b) (a₂ : u 12 = E.flags)
    (cheap : E.waiting.length * E.unit G O ≤ E.site.entry.cost) :
    Leads G.p G.lib ⟨btcdRV64BlockOrphansBase, u, m⟩ (orphanReturn G V C O E u) := by
  have lib := fixed.libs.index
  have coins := fixed.libs.coins
  have rt := fixed.libs.rt
  have jumps := code.best.jumps
  have maps' := code.best.index
  have block := code.block
  have entry : E.site.entry = ⟨u 2, holdRanges E.site.i E.site.v (orphanWrites u E.site.b
      E.waiting) ++ (ms ++ (E.waiting.flatMap Orphan.cells ++ os) ++ s.ranges),
      E.site.entry.cost, m⟩ := by
    conv => lhs; rw [site]
  have old : E.site.old = E.waiting.map Orphan.field ++
      (ms ++ (E.waiting.flatMap Orphan.cells ++ os) ++ s.ranges) := by
    conv => lhs; rw [site]
  have kept : E.site.kept = ms ++ (E.waiting.flatMap Orphan.cells ++ os) := by
    conv => lhs; rw [site]
  have low' : E.site.base = m := by
    conv => lhs; rw [site]
  have at_ : E.site.sp = u 2 - BitVec.ofNat 64 224 := by
    conv => lhs; rw [site]
  obtain ⟨sp, sp'⟩ : ∃ sp, sp = E.site.sp := ⟨_, rfl⟩
  obtain ⟨b, b'⟩ : ∃ b, b = E.site.b := ⟨_, rfl⟩
  have top : u 2 = sp + 224#64 := by rw [sp']; exact fixed.top
  have eq : u 2 + 8#64 = sp + 232#64 := by
    rw [top, BitVec.add_assoc]
    rfl
  obtain ⟨run, grants⟩ := Ready.hold (gs := E.waiting.map Orphan.field) ready able (d := E.depth)
    (n := 224) le_rfl (by decide) at_ fixed.given.best.site off clear offs index held
  have same : holdOpen u m E.site.entry.cost E.site.b E.site.i E.site.v E.site.sp
      (orphanWrites u E.site.b E.waiting) (E.waiting.map Orphan.field)
      (ms ++ (E.waiting.flatMap Orphan.cells ++ os)) s.ranges = E.site := by
    rw [at_]
    exact site.symm
  rw [same] at run grants
  have frame : Owned G.p.readable G.p.writable 8 (sp, 256) := sp' ▸ fixed.frame
  have guard_low : (readLE E.inputs.start (G.thread + 16#64) 8).toNat < (sp + 128#64).toNat := by
    rw [show sp + 128#64 = u 2 + 18446744073709551520#64 by rw [top]; bv_omega]
    exact ready.stack.bound_below (n := 96) rfl (by omega)
  set F := orphanFrame E.site.sp E.site.b ++ E.waiting.map Orphan.field with frameF
  have cut : F.Pairwise Apart ∧ Covered F ((E.site.sp, 224) ::
      orphanWrites u E.site.b E.waiting) ∧ Apart (sp, 224) (b + 124#64, 24) ∧
      Apart (sp + 232#64, 24) (b + 124#64, 24) := by
    have all := run.apart
    have big : ((sp, 224) :: (sp + 232#64, 24) :: (b + 240#64, 16) :: (b + 124#64, 24) ::
        E.waiting.map Orphan.field).Pairwise Apart := by
      have := (List.pairwise_cons.mp (List.pairwise_cons.mp
        (List.pairwise_cons.mp all).2).2).2
      rw [← sp', ← b'] at this
      rwa [← eq]
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp big
    have shape : F = [(sp, 8), (sp + 8#64, 40), (sp + 48#64, 96), (sp + 144#64, 80)] ++
        ((sp + 232#64, 24) :: (b + 240#64, 16) :: (b + 124#64, 24) ::
          E.waiting.map Orphan.field) := by
      rw [frameF, ← sp', ← b']
      rfl
    have parts : ∀ r ∈ [(sp, 8), (sp + 8#64, 40), (sp + 48#64, 96), (sp + 144#64, 80)],
        Part r (sp, 224) := fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> region
    refine ⟨?_, fun r mem => ?_, first _ (.tail _ (.tail _ (.head _))),
      (List.pairwise_cons.mp rest).1 _ (.tail _ (.head _))⟩
    · rw [shape]
      refine List.pairwise_append.mpr ⟨?_, rest, fun a one d two =>
        (first d two).mono (parts a one)⟩
      refine List.pairwise_cons.mpr ⟨fun r mem => ?_, List.pairwise_cons.mpr ⟨fun r mem => ?_,
        List.pairwise_cons.mpr ⟨fun r mem => ?_, List.pairwise_singleton _ _⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> region
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> region
      · obtain rfl := List.mem_singleton.mp mem
        region
    · rw [shape] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact ⟨_, sp' ▸ List.mem_cons_self, parts r mem⟩
      · refine ⟨r, .tail _ ?_, .refl⟩
        rwa [orphanWrites, eq, ← b']
  replace run := run.cover cut.2.1 cut.1
  have part {r : Word × Nat} (mem : r ∈ orphanFrame sp b) : r ∈ F := by
    rw [sp', b'] at mem
    exact List.mem_append_left _ mem
  have guard := run.now.world.guard
  have guard_in := run.now.world.guard_in
  have still := run.now.world.still
  have first := fixed.given.best.first
  have thread := fixed.thread
  have link := fixed.ret
  have own := fixed.frame
  rw [← sp'] at run
  go_run
  rw [ite_eq_left guard_low]
  go_run 112
  have cross : ∀ a ∈ orphanFrame E.site.sp E.site.b, ∀ o ∈ E.waiting, Apart a o.field :=
    fun a one o mem => (List.pairwise_append.mp cut.1).2.2 a one _ (List.mem_map_of_mem mem)
  have cover : Covered [(sp, 8), (sp + 144#64, 80), (sp + 232#64, 24)] F :=
    fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      have one {r : Word × Nat} (mem : r ∈ orphanFrame sp b) : r ∈ F :=
        List.mem_append_left _ (sp' ▸ b' ▸ mem)
      rcases mem with rfl | rfl | rfl
      · exact ⟨_, one (.head _), .refl⟩
      · exact ⟨_, one (.tail _ (.tail _ (.tail _ (.head _)))), .refl⟩
      · exact ⟨_, one (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), .refl⟩
  refine leads_known (fun m' => Changes F m m' ∧
    Changes [(sp, 8), (sp + 144#64, 80), (sp + 232#64, 24)] m m' ∧
    readLE m' sp 8 = E.ret ∧ readLE m' (sp + 232#64) 8 = E.site.b ∧
    readLE m' (sp + 248#64) 4 = E.flags ∧ readLE m' (sp + 144#64) 8 = u 11 ∧
    Changes [(sp, 256)] m m' ∧ ProcessCode G C O m')
    ?_ fun m' ⟨stores, small, back, chain, flags, slot, whole, code'⟩ => ?_
  · refine ⟨by hold_stores, by hold_stores, ?_, ?_, ?_, ?_, by region, code⟩
    · simp only [readMemory]
    · simp only [readMemory]
    · simp only [readMemory]
      have small := fixed.flags
      rw [BitVec.ushiftRight_zero]
      exact BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt small,
          Nat.mod_eq_of_lt (by omega)])
    · simp only [readMemory]
  have quiet : ∀ r ∈ ms ++ (E.waiting.flatMap Orphan.cells ++ os), Same r m m' := fun r mem =>
    same_off stores fun x one => run.clear r (kept ▸ mem) x (mem_ranges.mpr (.inr one))
  have fields : ∀ o ∈ E.waiting, Same o.field m m' := fun o mem =>
    same_off small fun x one => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      have away {r : Word × Nat} (one : r ∈ orphanFrame E.site.sp E.site.b) :
          Apart o.field r := (cross r one o mem).symm
      rcases one with rfl | rfl | rfl
      · exact away (sp' ▸ .head _)
      · exact away (sp' ▸ .tail _ (.tail _ (.tail _ (.head _))))
      · exact away (sp' ▸ .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have next := (run.scratch lib coins (q' := Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put
    (Btcd.RiscV.put u 7 10#64) 6 1#64) 5 (sp + 144#64)) 2 sp) stores rfl rfl).rebase
  have blocks' := BlocksAt.renew (H := E.site) (show BlocksAt G V C E.inputs E.site.base E.site.b
      E.site.i E.site.v s t E.coins W f T ms k by rw [low']; exact blocks) lib
    (run.scratch lib coins (q' := Btcd.RiscV.put u 2 sp) stores rfl rfl) fun r mem =>
      kept ▸ List.mem_append_left _ mem
  have frameQueue : Owned G.p.readable G.p.writable 8 (sp + 144#64, 8 * 10) :=
    show Owned G.p.readable G.p.writable 8 (sp + 144#64, 80) by region
  have queue : HashQueue G E.inputs m' (sp + 144#64) 10 [E.hash] := by
    refine ⟨by simp, by decide, frameQueue, fun i K one => ?_⟩
    match i, one with
    | 0, one =>
      obtain rfl := Option.some.inj one
      rw [show sp + 144#64 + BitVec.ofNat 64 (8 * 0) = sp + 144#64 from BitVec.add_zero _, slot]
      exact text
  have loop : OrphanLoop G V C O E E.inputs { E.site with base := m' } [] s t W E.coins f T ms os
      k E.pool E.waiting E.coins.count k E.site.entry.cost (sp + 144#64) 10 [E.hash] [E.hash]
      (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put u 7 10#64) 6 1#64) 5
        (sp + 144#64)) 2 sp) m' := by
    have held' : Same (E.site.b + 124#64, 24) m m' := same_off small fun y one => by
      have lockApart := cut.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rw [← b']
      rcases one with rfl | rfl | rfl
      · exact (lockApart.1.mono (show Part (sp, 8) (sp, 224) by region)).symm
      · exact (lockApart.1.mono (show Part (sp + 144#64, 80) (sp, 224) by region)).symm
      · exact lockApart.2.symm
    exact
      { state :=
          { run := next
            base := rfl
            blocks := blocks'
            grants := fun r mem => grants r mem
            origin := fun r mem => by
              have mem' : r ∈ ms ++ (E.waiting.flatMap Orphan.cells ++ os) ++ s.ranges :=
                List.mem_append_left _ mem
              have first : Fresh G m m E.site.old r := fun y hit =>
                ⟨(able r mem' y hit).1, (able r mem' y hit).2.1, (ready.shown r mem' y hit).live,
                  fun _ => ⟨r, old ▸ List.mem_append_right _ mem', hit⟩⟩
              change Fresh G E.site.entry.mem m' E.site.old r
              rw [entry]
              exact Fresh.later first
                (next.now.held r (List.mem_append_right _ (kept ▸ mem))) .refl
            pool := fixed.orphans.same pool fun r mem =>
              quiet r (List.mem_append_right _ (List.mem_append_right _ mem))
            listed := listed
            ready := fun o mem => (waiting o mem).more ⟨fun _ => id, fun _ _ => rfl⟩
              (waiting o mem).block.fresh (fields o mem) fun r one => quiet r
                (List.mem_append_right _ (List.mem_append_left _
                  (List.mem_flatMap.mpr ⟨o, mem, one⟩)))
            far := far
            far' := far'
            apart := apart
            fields := fun o mem => ⟨List.mem_append_right _ (List.mem_append_right _
              (List.mem_map_of_mem mem)), old ▸ List.mem_append_left _ (List.mem_map_of_mem mem)⟩
            headers := headers
            coins := Nat.le_refl _
            size := Nat.le_refl _
            clean := clean
            short := short
            taken := taken.same held' }
        site := ⟨rfl, rfl, rfl, rfl⟩
        next := HoldNext.refl
        alive := fun _ => id
        news := ⟨[], NewInputs.nil⟩
        code := code'
        queue := queue
        array := ⟨_, List.mem_cons_self, sp' ▸ .refl⟩
        link := sp' ▸ back
        chain := sp' ▸ chain
        flags := sp' ▸ flags
        stored := fun _ _ => id
        only := fun _ _ => .inl
        pool := fun _ _ => id
        gone := fun K x B one none => by
          rw [one] at none
          cases none
        sub := fun _ => id
        coins := Nat.add_le_add_right count _
        size := Nat.add_le_add_right size _
        cost := cheap
        queued := fun K mem => by
          obtain rfl := List.mem_singleton.mp mem
          exact stored
        few := by
          rw [List.length_singleton]
          omega
        waiting := fun K one => by
          rcases one with rfl | ⟨o, mem, got, -⟩
          · exact .inl (List.mem_singleton.mpr rfl)
          · rw [(waiting o mem).block.fresh] at got
            cases got }
  exact (leads_orphanLoops fixed (2 * E.waiting.length + 1)).1 E.inputs _ [] s t W E.coins f T ms
    os k E.pool E.waiting E.coins.count k E.site.entry.cost (sp + 144#64) 10 [E.hash] _ m' loop
    le_rfl sp' thread a₀ rfl rfl rfl

end BtcLean.Impl.ISA.RV64.Chain
