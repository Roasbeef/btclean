import BtcLean.Impl.ISA.BlockImages.BtcdBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.BlockAnswer
import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanAccept
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.HoldHash
import BtcLean.Impl.ISA.RV64.Chain.HoldMemory
import BtcLean.Impl.ISA.RV64.Chain.HoldReads
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.OrphanFixed
import BtcLean.Impl.ISA.RV64.Chain.OrphanLoop
import BtcLean.Impl.ISA.RV64.Chain.OrphanLoopStep
import BtcLean.Impl.ISA.RV64.Chain.OrphanStep
import BtcLean.Impl.ISA.RV64.Chain.OrphansDone

/-!
  # btcd's processOrphans looks up the waiting blocks

  The function processOrphans gets a new block and accepts the orphans that wait for it, and then
  the orphans that wait for those. It keeps the hashes of the accepted blocks in an array.

  Checked claims:
  * `orphanReturn_of`: the function returns.
  * `OrphanLoop.done`: it returns from a state of the loop.
  * `leads_orphanLookup`: it takes a hash from the array and looks for blocks that wait for it.
    If there is none, then it goes on with the next hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {E : OrphanEntry}
  {S : Given} {H : HoldSite} {A ms os : List (Word × Nat)} {s : BestStore} {t d g w p : Word}
  {W : Word → Word} {c : CoinState} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {k count nodes e cap n : Nat} {P : Orphans}
  {es : List Orphan} {Ks pending : List Hash256} {q u : Nat → Word} {m : Memory} {Z : SetView}
  {times : Nat → Prop} {o : State}

/-- The return of the call. -/
def orphanReturn (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView) (E : OrphanEntry)
    (u : Nat → Word) : State → Prop :=
  Returned G ⟨btcdRV64BlockOrphansBase, u, E.site.entry.mem⟩ E.site.entry.writes E.site.entry.cost
    fun q heap => OrphansDone G V C O E.inputs E.site.entry.mem E.site.old E.site.b E.site.i
      E.site.v E.coins E.pool E.waiting E.hash q heap

/-- The function returns. It owns the best chain and the pool. -/
theorem orphanReturn_of (fixed : OrphanFixed G V C O E d g w Z times u)
    {F : List (Word × Nat)} {l : List BlockHeader} {depth : Nat}
    (site : H.b = E.site.b ∧ H.i = E.site.i ∧ H.v = E.site.v)
    (next : HoldNext G E.site H.entry H.old)
    (news : ∃ N, NewInputs G E.site.entry.mem E.inputs S N)
    (run : HoldRun G V C S H F [] s t l W c depth e q o.mem)
    (blocks : BlocksAt G V C S o.mem H.b H.i H.v s t c W f T ms k)
    (pool : O.holds S o.mem E.site.b os P)
    (lock : LockAt o.mem (E.site.b + 124#64) 1#64 0xc0000000#64 0#64)
    (origin : ∀ r ∈ ms ++ os, Fresh G H.entry.mem o.mem H.old r)
    (stored : ∀ K B, E.coins.stored K = some B → c.stored K = some B)
    (only : ∀ K B, c.stored K = some B → E.coins.stored K = some B ∨
      ∃ o ∈ E.waiting, o.block = B ∧ B.header.hash = K)
    (less : ∀ K x, P K = some x → E.pool K = some x)
    (at_ : o.pc = u 1) (top : o.regs 2 = u 2) (thread : o.regs 27 = u 27)
    (result : o.regs 10 = 0#64 ∧ o.regs 11 = 0#64 ∧
        (∀ K x B, E.pool K = some (x, B) → P K = none → c.stored K = some B) ∧
        (∀ K x B, P K = some (x, B) → B.header.prevBlockHash ≠ E.hash ∧
          ∀ a ∈ E.waiting, c.stored a.block.header.hash = some a.block →
            B.header.prevBlockHash ≠ a.block.header.hash) ∨
      o.regs 10 = ruleErrorTable) : orphanReturn G V C O E u o := by
  obtain ⟨N, news⟩ := news
  have last := news.last run.now.world.still
  have coins : CoinLibrary G V C H.b := site.1.symm ▸ fixed.libs.coins
  refine next.ends _ u _ o fixed.base.symm (HoldRun.returned run at_ top thread
    (fixed.base.symm.trans next.base.symm) ⟨?_⟩)
  have fresh : ∀ r ∈ ms ++ os ++ s.ranges, Fresh G E.site.entry.mem o.mem E.site.old r := by
    intro r mem
    refine next.fresh r _ ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact origin r mem
    · exact run.fresh r mem
  refine ⟨N, s, t, c, W, f, T, ms, os, k, P, news.fresh run.now.world, fresh,
    news.more.trans last, ?_, fixed.orphans.extend pool last, lock, stored, only, less, result⟩
  have lifted := blocks.lift coins last
  rwa [site.1, site.2.1, site.2.2] at lifted

/-- The function returns from a state of the loop. -/
theorem OrphanLoop.done (fixed : OrphanFixed G V C O E d g w Z times u)
    (h : OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks pending q m)
    (at_ : o.pc = u 1) (top : o.regs 2 = u 2) (thread : o.regs 27 = u 27) (mem : o.mem = m)
    (result : o.regs 10 = 0#64 ∧ o.regs 11 = 0#64 ∧
        (∀ K x B, P K = some (x, B) → B.header.prevBlockHash ≠ E.hash ∧
          ∀ a ∈ E.waiting, c.stored a.block.header.hash = some a.block →
            B.header.prevBlockHash ≠ a.block.header.hash) ∨
      o.regs 10 = ruleErrorTable) : orphanReturn G V C O E u o := by
  subst mem
  have pool := h.state.pool
  rw [h.site.1] at pool
  have lock := h.state.taken
  rw [h.site.1] at lock
  refine orphanReturn_of fixed ⟨h.site.1, h.site.2.1, h.site.2.2.1⟩ h.next h.news h.state.run
    h.state.blocks pool lock (fun r mem => h.state.origin r ?_) h.stored h.only h.pool at_ top
    thread ?_
  · rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ (List.mem_append_right _ mem)
  · rcases result with ⟨one, two, free⟩ | error
    · exact .inl ⟨one, two, h.gone, free⟩
    · exact .inr error

/-- The head of the loop over the pending hashes, for a measure of at most `n`. -/
def orphanHead (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView) (E : OrphanEntry)
    (u : Nat → Word) (n : Nat) : Prop :=
  ∀ (S : Given) (H : HoldSite) (A : List (Word × Nat)) (s : BestStore) (t : Word)
    (W : Word → Word) (c : CoinState) (f : List (BitVec 8) → Word)
    (T : Hash256 → List BlockHeader) (ms os : List (Word × Nat)) (k : Nat) (P : Orphans)
    (es : List Orphan) (count nodes e : Nat) (p : Word) (cap : Nat) (Ks : List Hash256)
    (q : Nat → Word) (m : Memory),
    OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks Ks q m →
    2 * es.length + Ks.length ≤ n → q 2 = E.site.sp → q 27 = G.thread → q 10 = E.site.b →
    q 5 = p → q 6 = BitVec.ofNat 64 Ks.length → q 7 = BitVec.ofNat 64 cap →
    Leads G.p G.lib ⟨0x2e9df8#64, q, m⟩ (orphanReturn G V C O E u)

/-- The head of the loop over the orphans, for at most `n` waiting blocks and a measure of at
most `len`. -/
def orphanBody (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView) (E : OrphanEntry)
    (u : Nat → Word) (n len : Nat) : Prop :=
  ∀ (S : Given) (H : HoldSite) (A : List (Word × Nat)) (s : BestStore) (t : Word)
    (W : Word → Word) (c : CoinState) (f : List (BitVec 8) → Word)
    (T : Hash256 → List BlockHeader) (ms os : List (Word × Nat)) (k : Nat) (P : Orphans)
    (es : List Orphan) (count nodes e : Nat) (p : Word) (cap : Nat) (Ks : List Hash256)
    (K : Hash256) (a : Word) (q : Nat → Word) (m : Memory),
    OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks (K :: Ks) q m →
    es.length ≤ n → 2 * es.length + Ks.length ≤ len → q 2 = E.site.sp → q 27 = G.thread →
    q 10 = E.site.b → q 9 = p → q 5 = BitVec.ofNat 64 Ks.length → q 7 = BitVec.ofNat 64 cap →
    q 6 = 0#64 → q 13 = a → Text G S a K.bytes → readLE m (E.site.sp + 112#64) 8 = a →
    Leads G.p G.lib ⟨0x2e9e40#64, q, m⟩ (orphanReturn G V C O E u)

set_option maxRecDepth 65536 in
/-- The function looks up the blocks that wait for the block with the hash at `a`. -/
theorem leads_orphanLookup (fixed : OrphanFixed G V C O E d g w Z times u)
    {K : Hash256} {a : Word}
    (h : OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks (K :: Ks) q m)
    (at_ : q 2 = E.site.sp) (thread : q 27 = G.thread) (self : q 10 = E.site.b)
    (ptr : q 9 = p) (len : q 5 = BitVec.ofNat 64 Ks.length) (room : q 7 = BitVec.ofNat 64 cap)
    (index : q 6 = 0#64) (hash : q 13 = a) (text : Text G S a K.bytes)
    (slot : readLE m (E.site.sp + 112#64) 8 = a)
    (outer : orphanHead G V C O E u (2 * es.length + Ks.length))
    (found : ∀ (H' : HoldSite) (e' : Nat) (q' : Nat → Word) (heap : Memory),
      OrphanLoop G V C O E S H' A s t W c f T ms os k P es count nodes e' p cap Ks (K :: Ks) q'
        heap → q' 2 = E.site.sp → q' 27 = G.thread → q' 6 = 0#64 →
      readLE heap (E.site.sp + 80#64) 8 = BitVec.ofNat 64 Ks.length →
      readLE heap (E.site.sp + 88#64) 8 = BitVec.ofNat 64 cap →
      readLE heap (E.site.sp + 96#64) 8 = 0#64 → readLE heap (E.site.sp + 104#64) 8 = p →
      readLE heap (E.site.sp + 112#64) 8 = a →
      (∃ K' x B, P K' = some (x, B) ∧ B.header.prevBlockHash = K) →
      Leads G.p G.lib ⟨0x2e9e66#64, q', heap⟩ (orphanReturn G V C O E u)) :
    Leads G.p G.lib ⟨0x2e9e40#64, q, m⟩ (orphanReturn G V C O E u) := by
  have run := h.state.run
  have lib := fixed.libs.index
  have rt := fixed.libs.rt
  have coins : CoinLibrary G V C H.b := h.site.1.symm ▸ fixed.libs.coins
  have code := h.code.block
  have codes := h.code
  have jumps := h.code.best.jumps
  have maps' := h.code.best.index
  have sp : H.sp = E.site.sp := h.site.2.2.2
  have frame : Owned G.p.readable G.p.writable 8 (H.sp, 256) := sp ▸ fixed.frame
  have flag := rt.flag
  have given : ProcessGiven G V C S E.site.b E.site.i E.site.v d g w Z times :=
    fixed.given.more (h.news.elim fun _ news => news.more)
  have maps := given.maps
  have mapsOwn := given.mapsOwn
  have first : Shown G.p.readable 1 (a, 1) := by
    have shown := text.shown
    rw [K.2] at shown
    region
  rw [← sp] at at_ slot
  set F := orphanFrame E.site.sp E.site.b ++ (A ++ es.map Orphan.field) with frameF
  have part {u : Word × Nat} (mem : u ∈ orphanFrame H.sp E.site.b) : u ∈ F :=
    List.mem_append_left _ (sp ▸ mem)
  have cover : Covered [(H.sp + 48#64, 96), (H.sp + 8#64, 40), (H.sp + 144#64, 80)] F :=
    fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact ⟨_, part (.tail _ (.tail _ (.head _))), .refl⟩
      · exact ⟨_, part (.tail _ (.head _)), .refl⟩
      · exact ⟨_, part (.tail _ (.tail _ (.tail _ (.head _)))), .refl⟩
  have data : Apart (E.site.b + 224#64, 8) (H.sp + 48#64, 96) := fun x one two => by
    have able := run.now.able (H.sp + 48#64, 96)
      (mem_ranges.mpr (.inr (part (.tail _ (.tail _ (.head _)))))) x two
    exact able.2.2 (mapsOwn x ((show Part (E.site.b + 224#64, 8) (E.site.b + 216#64, 16) by
      region) x one))
  have quiet {m' : Memory} (stores : Changes F m m') : ∀ r ∈ H.kept, Same r m m' :=
    fun r mem => same_off stores fun u at_ =>
      run.clear r mem u (mem_ranges.mpr (.inr at_))
  have locals : ∀ r ∈ [(H.sp + 48#64, 96), (H.sp + 144#64, 80), (H.sp, 8), (H.sp + 232#64, 24)],
      r ∈ F := fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact part (.tail _ (.tail _ (.head _)))
    · exact part (.tail _ (.tail _ (.tail _ (.head _))))
    · exact part (.head _)
    · exact part (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  hold_facts
  go_run
  have pool := h.state.pool
  rw [h.site.1] at pool
  have kept : ∀ r ∈ os, r ∈ H.kept := fun r mem =>
    (h.state.grants r (List.mem_append_right _ (List.mem_append_right _ mem))).1
  replace pool : O.holds S H.base E.site.b os P := h.state.base.symm ▸ pool
  have here : O.holds S m E.site.b os P := h.state.base ▸ pool
  hold_call (run.scratch lib coins ?_ ?_ ?_).work lib coins
    (fixed.orphans.wait S _ _ os P K ((run.scratch lib coins ?_ ?_ ?_).reads ?_ ?_ kept
      (show G.deep ≤ E.depth by have := fixed.deep; omega) (Nat.zero_le _) ?_) ?_ ?_ ?_ ?_)
    ?_ (Nat.zero_le _) with [q₁, heap] slice
  · exact fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, part (.tail _ (.head _)), by region⟩
  · refine fixed.orphans.same here fun r mem => quiet ?_ r (kept r mem)
    hold_stores
  · exact fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, part (.tail _ (.head _)), by region⟩
  have whole : Spares F [(E.site.sp + 8#64, 40), (E.site.sp + 48#64, 96)] _ heap :=
    spares_wider spares fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, .head _, by rw [sp]; region⟩
  replace spares := fun r mem => spares r (locals r mem)
  change Spares [(H.sp + 48#64, 96), (H.sp + 144#64, 80), (H.sp, 8), (H.sp + 232#64, 24)]
    [(H.sp + 8#64, 24)] _ heap at spares
  have h₁ := h.step lib fixed.orphans run (by rw [← sp]; region) whole codes
    (show es.length * E.unit G O ≤ e - 0 by have := h.cost; omega)
  have word {o : Nat} {v : Word} (low : 80 ≤ o) (high : o ≤ 112)
      (before : readLE _ (H.sp + BitVec.ofNat 64 o) 8 = v) :
      readLE heap (H.sp + BitVec.ofNat 64 o) 8 = v :=
    (read_spares spares (show Part (H.sp + BitVec.ofNat 64 o, 8) (H.sp + 48#64, 96) by region)
      (.head _) (by region)).trans before
  obtain ⟨shownSlice, cases⟩ := slice
  go_run
  rcases cases with ⟨zero, free⟩ | ⟨n', K', x, B, positive, small, count', array, ptr, shown,
    mine, held, some, prev⟩
  · rw [zero, ite_eq_left (show (0#64 : Word).toInt ≤ 0 by decide)]
    go_run 112
    refine outer S { H with base := heap } A s t W c f T ms os k P es count nodes (e - 0) p cap Ks _
      heap ((h₁.drop free).regs lib coins rfl rfl) le_rfl (run.top.trans sp) run.thread ?_ rfl rfl
      rfl
    change readLE m (H.sp + 232#64) 8 = E.site.b
    rw [sp]
    exact h.chain
  rw [count', ite_eq_right (show ¬(BitVec.ofNat 64 n').toInt ≤ 0 by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    omega)]
  refine found { H with base := heap } (e - 0) _ heap (h₁.regs lib coins rfl rfl)
    (run.top.trans sp) run.thread rfl ?_ ?_ ?_ ?_ ?_ ⟨K', x, B, some, prev⟩
  all_goals rw [← sp]
  · exact word (o := 80) (by decide) (by decide) (by simp only [readMemory])
  · exact word (o := 88) (by decide) (by decide) (by simp only [readMemory])
  · exact word (o := 96) (by decide) (by decide) (by simp only [readMemory])
  · exact word (o := 104) (by decide) (by decide) (by simp only [readMemory])
  · exact word (o := 112) (by decide) (by decide) (by simp only [readMemory])

end BtcLean.Impl.ISA.RV64.Chain
