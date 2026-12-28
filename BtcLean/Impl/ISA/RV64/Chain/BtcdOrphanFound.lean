import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanLookup

/-!
  # btcd's processOrphans takes the first waiting block

  Checked claims:
  * `leads_orphanFound`: if a block waits for the hash, then the function loads it and asks for
    its hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {E : OrphanEntry}
  {S : Given} {H : HoldSite} {A ms os : List (Word × Nat)} {s : BestStore} {t d g w p : Word}
  {W : Word → Word} {c : CoinState} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {k count nodes e cap : Nat} {P : Orphans}
  {es : List Orphan} {Ks : List Hash256} {q u : Nat → Word} {m : Memory} {Z : SetView}
  {times : Nat → Prop}

set_option maxRecDepth 65536 in
/-- The function takes the first block that waits for the block with the hash at `a`. -/
theorem leads_orphanFound (fixed : OrphanFixed G V C O E d g w Z times u)
    {K : Hash256} {a : Word}
    (h : OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks (K :: Ks) q m)
    (at_ : q 2 = E.site.sp) (thread : q 27 = G.thread)
    (len : readLE m (E.site.sp + 80#64) 8 = BitVec.ofNat 64 Ks.length)
    (room : readLE m (E.site.sp + 88#64) 8 = BitVec.ofNat 64 cap)
    (zero : readLE m (E.site.sp + 96#64) 8 = 0#64) (ptr : readLE m (E.site.sp + 104#64) 8 = p)
    (slot : readLE m (E.site.sp + 112#64) 8 = a) (text : Text G S a K.bytes)
    (waits : ∃ K' x B, P K' = some (x, B) ∧ B.header.prevBlockHash = K)
    (next : ∀ (H' : HoldSite) (e' : Nat) (q' : Nat → Word) (heap : Memory) (o : Orphan)
      (op : Word),
      OrphanLoop G V C O E S H' A s t W c f T ms os k P es count nodes e' p cap Ks (K :: Ks) q'
        heap → o ∈ es → o.block.header.prevBlockHash = K →
      P o.block.header.hash = some (o.x, o.block) → q' 2 = E.site.sp → q' 27 = G.thread →
      readLE heap (E.site.sp + 80#64) 8 = BitVec.ofNat 64 Ks.length →
      readLE heap (E.site.sp + 88#64) 8 = BitVec.ofNat 64 cap →
      readLE heap (E.site.sp + 96#64) 8 = 0#64 → readLE heap (E.site.sp + 104#64) 8 = p →
      readLE heap (E.site.sp + 112#64) 8 = a → readLE heap (E.site.sp + 128#64) 8 = op →
      readLE heap op 8 = o.x → Shown G.p.readable 8 (op, 8) → (∃ v ∈ os, Part (op, 8) v) →
      Text G S (q' 10) o.block.header.hash.bytes →
      Leads G.p G.lib ⟨0x2e9f38#64, q', heap⟩ (orphanReturn G V C O E u)) :
    Leads G.p G.lib ⟨0x2e9e66#64, q, m⟩ (orphanReturn G V C O E u) := by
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
  rw [← sp] at at_ len room zero ptr slot
  have chain : readLE m (H.sp + 232#64) 8 = E.site.b := by
    rw [sp]
    exact h.chain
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
  have kept : ∀ r ∈ os, r ∈ H.kept := fun r mem =>
    (h.state.grants r (List.mem_append_right _ (List.mem_append_right _ mem))).1
  have here : O.holds S m E.site.b os P := by
    have pool := h.state.pool
    rwa [h.site.1] at pool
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
  hold_call (run.scratch lib coins ?_ ?_ ?_).work lib coins
    (fixed.orphans.wait S _ _ os P K ((run.scratch lib coins ?_ ?_ ?_).reads ?_ ?_ kept
      (show G.deep ≤ E.depth by have := fixed.deep; omega) (Nat.zero_le _) ?_) ?_ ?_ ?_ ?_)
    ?_ (Nat.zero_le _) with [q₁, heap] slice
  · exact fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, part (.tail _ (.head _)), by region⟩
  · exact fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, part (.tail _ (.head _)), by region⟩
  have whole : Spares F [(E.site.sp + 8#64, 40), (E.site.sp + 48#64, 96)] m heap :=
    spares_wider spares fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, .head _, by rw [sp]; region⟩
  have h₁ := h.step lib fixed.orphans run (m' := m) (fun _ _ => rfl) whole codes
    (show es.length * E.unit G O ≤ e - 0 by have := h.cost; omega)
  replace spares := fun r mem => spares r (locals r mem)
  change Spares [(H.sp + 48#64, 96), (H.sp + 144#64, 80), (H.sp, 8), (H.sp + 232#64, 24)]
    [(H.sp + 8#64, 24)] m heap at spares
  obtain ⟨shownSlice, cases⟩ := slice
  obtain ⟨K₀, x₀, B₀, some₀, prev₀⟩ := waits
  rcases cases with ⟨-, free⟩ | ⟨n', K', x, B, positive, small, count', array, ptr', shown,
    mine, held, some, prev⟩
  · exact absurd prev₀ (free K₀ x₀ B₀ some₀)
  go_run
  rw [ite_eq_right (show ¬(BitVec.ofNat 64 n').toNat ≤ 0 by
    rw [BitVec.toNat_ofNat]
    omega)]
  go_run
  obtain ⟨v, inPool, opPart⟩ := mine
  have opFar : Apart (readLE heap (readLE heap (q₁ 10) 8) 8, 8) (H.sp + 48#64, 96) :=
    fun x one two => run.clear v (kept v inPool) (H.sp + 48#64, 96)
      (mem_ranges.mpr (.inr (part (.tail _ (.tail _ (.head _)))))) x (opPart x one) two
  rw [ite_eq_right ptr']
  go_run
  obtain ⟨o, member, rfl, rfl, rfl⟩ := h₁.state.listed K' x B some
  have ready := h₁.state.ready o member
  have field : Away o.field [(E.site.sp + 8#64, 40), (E.site.sp + 48#64, 96)] := by
    have at_ : o.field ∈ A ++ es.map Orphan.field :=
      List.mem_append_right _ (List.mem_map_of_mem member)
    exact orphan_quiet run.apart.tail.tail.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ at_)))))
  have fieldOwn := fixed.fields o (h₁.sub o member)
  have inF : o.field ∈ F := List.mem_append_right _
    (List.mem_append_right _ (List.mem_map_of_mem member))
  have cellFar : Apart (H.sp + 128#64, 8) (o.x + 56#64, 8) := fun x one two =>
    field (E.site.sp + 48#64, 96) (.tail _ (.head _)) x
      ((show Part (o.x + 56#64, 8) o.field by region) x two)
      ((show Part (H.sp + 128#64, 8) (E.site.sp + 48#64, 96) by rw [sp]; region) x one)
  have run₁ := h₁.state.run
  change HoldRun G V C S { H with base := heap } F [] s t (C.after c.chain).headers W c E.depth
    (e - 0) q₁ heap at run₁
  have cached : readLE (Btcd.RiscV.storeLE 8 heap (H.sp + 128#64)
      (readLE heap (readLE heap (q₁ 10) 8) 8)) (o.x + 56#64) 8 = readLE heap (o.x + 56#64) 8 := by
    simp only [readMemory]
  have sparesWait := spares
  hold_call (run₁.scratch lib coins ?_ ?_ ?_).hashKnown lib coins ?_ ?_ ?_ ?_ ?_ ?_ ?_
    with [q₂, heap₂] answer
  · exact codes.hash
  · exact fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, part (.tail _ (.head _)), by region⟩
      · exact ⟨_, inF, by region⟩
  · refine separate_of (List.pairwise_cons.mpr ⟨fun r mem => ?_, List.pairwise_singleton _ _⟩)
      fun _ _ _ mem => nomatch mem
    obtain rfl := List.mem_singleton.mp mem
    exact fun x one two => field (E.site.sp + 8#64, 40) (.head _) x
      ((show Part (o.x + 56#64, 8) o.field by region) x two)
      ((show Part (H.sp + 8#64, 8) (E.site.sp + 8#64, 40) by rw [sp]; region) x one)
  · have := fixed.deep
    omega
  · rw [cached]
    exact ready.cached
  have whole : Spares F [(E.site.sp + 8#64, 40), (E.site.sp + 48#64, 96)]
      (Btcd.RiscV.storeLE 8 heap (H.sp + 128#64) (readLE heap (readLE heap (q₁ 10) 8) 8))
      heap₂ := fun r mem x hit out => by
    by_cases cell : Hits (o.x + 56#64, 8) x
    · exact same_of_readLE le_rfl answer.2 x cell
    · refine spares r mem x hit (outside_iff.mpr fun v at_ other => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
      rcases at_ with rfl | rfl
      · exact outside_iff.mp out (E.site.sp + 8#64, 40) (.head _)
          ((show Part (H.sp + 8#64, 8) (E.site.sp + 8#64, 40) by rw [sp]; region) x other)
      · exact cell other
  have h₂ := h₁.step lib fixed.orphans run (by rw [← sp]; hold_stores) whole codes
    (show es.length * E.unit G O ≤ e - 0 - 0 by have := h.cost; omega)
  have cellClear : Apart (o.x + 56#64, 8) (H.sp + 48#64, 96) := fun x one two =>
    field (E.site.sp + 48#64, 96) (.tail _ (.head _)) x
      ((show Part (o.x + 56#64, 8) o.field by region) x one) (sp ▸ two)
  have word {n : Nat} {v : Word} (low : 80 ≤ n) (high : n ≤ 112)
      (before : readLE m (H.sp + BitVec.ofNat 64 n) 8 = v) :
      readLE heap₂ (H.sp + BitVec.ofNat 64 n) 8 = v := by
    rw [read_spares spares (show Part (H.sp + BitVec.ofNat 64 n, 8) (H.sp + 48#64, 96) by region)
      (locals _ (.head _)) (by region)]
    refine Eq.trans ?_ ((read_spares sparesWait
      (show Part (H.sp + BitVec.ofNat 64 n, 8) (H.sp + 48#64, 96) by region) (.head _)
      (by region)).trans before)
    simp only [readMemory]
  have pointer : readLE heap₂ (readLE heap (readLE heap (q₁ 10) 8) 8) 8 = o.x := by
    exact ((run.quiet v (kept v inPool)).read opPart).trans held
  refine next { H with base := heap₂ } (e - 0 - 0 - 0) q₂ heap₂ o
    (readLE heap (readLE heap (q₁ 10) 8) 8) ?_ member prev some ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ pointer
    shown ⟨v, inPool, opPart⟩ ?_
  · exact h₂
  · exact run.top.trans sp
  · exact run.thread
  · rw [← sp]
    exact word (n := 80) (by decide) (by decide) len
  · rw [← sp]
    exact word (n := 88) (by decide) (by decide) room
  · rw [← sp]
    exact word (n := 96) (by decide) (by decide) zero
  · rw [← sp]
    exact word (n := 104) (by decide) (by decide) ptr
  · rw [← sp]
    exact word (n := 112) (by decide) (by decide) slot
  · rw [← sp, read_spares spares (show Part (H.sp + 128#64, 8) (H.sp + 48#64, 96) by region)
      (locals _ (.head _)) (by region)]
    simp only [readMemory]
  · rw [answer.1, cached]
    exact ready.hash

end BtcLean.Impl.ISA.RV64.Chain
