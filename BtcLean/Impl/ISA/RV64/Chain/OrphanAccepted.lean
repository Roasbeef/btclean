import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanLookup

/-!
  # The loop after one block that waited has joined the database

  Checked claims:
  * `OrphanLoop.accepted`: when maybeAcceptBlock takes the block of an orphan that the function has
    removed from the pool, the loop has one orphan less and the hash of that block is pending.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {E : OrphanEntry}
  {S : Given} {H H' : HoldSite} {A ms ms' os os' N : List (Word × Nat)} {s s' : BestStore}
  {t t' p : Word} {W W' : Word → Word} {c c' : CoinState} {f f' : List (BitVec 8) → Word}
  {T T' : Hash256 → List BlockHeader} {k k' count nodes e cap : Nat} {P : Orphans}
  {es es' : List Orphan} {Ks : List Hash256} {K : Hash256} {o : Orphan} {q q' : Nat → Word}
  {m heap : Memory}

/-- The block of `o` has joined the database. The hash of the block is pending now. -/
theorem OrphanLoop.accepted
    (h : OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks (K :: Ks) q m)
    (member : o ∈ es) (pooled : P o.block.header.hash = some (o.x, o.block))
    (perm : es.Perm (o :: es'))
    (state : OrphanState G V C O (S.keep heap N) H'
      (orphanFrame E.site.sp E.site.b ++ (A ++ es'.map Orphan.field)) s' t' W' c' f' T' ms' os' k'
      (Function.update P o.block.header.hash none) es' (count + E.step) (nodes + 1) E.depth
      (e - O.cost - E.most) q' heap)
    (site : H'.b = H.b ∧ H'.i = H.i ∧ H'.v = H.v ∧ H'.sp = H.sp ∧ H'.entry.mem = heap)
    (next : HoldNext G H H'.entry H'.old)
    (stored : c'.stored = Function.update c.stored o.block.header.hash (some o.block))
    (inputs : Extends S (S.keep heap N)) (fresh : ∀ r ∈ N, Fresh G H.entry.mem heap [] r)
    (live : ∀ x, G.heap.live H.entry.mem x → G.heap.live heap x) (code : ProcessCode G C O heap)
    (stays : ∀ x ∈ (E.site.sp, 8) :: (E.site.sp + 144#64, 80) :: (E.site.sp + 232#64, 24) :: A,
      Same x m heap) :
    OrphanLoop G V C O E (S.keep heap N) H' A s' t' W' c' f' T' ms' os' k'
      (Function.update P o.block.header.hash none) es' (count + E.step) (nodes + 1)
      (e - O.cost - E.most) p cap Ks (o.block.header.hash :: K :: Ks) q' heap := by
  have absent : c.stored o.block.header.hash = none := (h.state.ready o member).block.fresh
  have old (K' : Hash256) (B : BtcLean.Block) (one : c.stored K' = some B) :
      c'.stored K' = some B := by
    rw [stored, Function.update_of_ne]
    · exact one
    rintro rfl
    rw [absent] at one
    cases one
  have less (K' : Hash256) (x : Word × BtcLean.Block)
      (got : Function.update P o.block.header.hash none K' = some x) : P K' = some x := by
    by_cases eq : K' = o.block.header.hash
    · rw [eq, Function.update_self] at got
      cases got
    rwa [Function.update_of_ne eq] at got
  have shorter : es.length = es'.length + 1 := by rw [perm.length_eq, List.length_cons]
  have waits := h.sub o member
  refine
    { state := state
      site := ⟨site.1.trans h.site.1, site.2.1.trans h.site.2.1, site.2.2.1.trans h.site.2.2.1,
        site.2.2.2.1.trans h.site.2.2.2⟩
      next := HoldNext.trans (H' := H) h.next next
      alive := fun x one => site.2.2.2.2 ▸ live x (h.alive x one)
      news := ?_
      code := code
      queue := ?_
      array := h.array
      link := ((stays _ (.head _)).read .refl).trans h.link
      chain := ?_
      flags := ?_
      stored := fun K' B one => old K' B (h.stored K' B one)
      only := fun K' B one => ?_
      pool := fun K' x one => h.pool K' x (less K' x one)
      gone := fun K' x B one gone => ?_
      sub := fun a mem => h.sub a (perm.mem_iff.mpr (.tail _ mem))
      coins := by
        have := h.coins
        rw [shorter, Nat.succ_mul] at this
        omega
      size := by
        have := h.size
        rw [shorter] at this
        omega
      cost := by
        have := h.cost
        rw [shorter, Nat.succ_mul] at this
        unfold OrphanEntry.unit at this ⊢
        omega
      queued := fun K' mem => ?_
      few := by
        have := h.few
        rw [shorter] at this
        simp only [List.length_cons] at this ⊢
        omega
      waiting := fun K' due => ?_ }
  · obtain ⟨N₀, news⟩ := h.news
    exact ⟨_, news.trans (NewInputs.keep inputs fresh) h.alive⟩
  · obtain ⟨v, inArray, piece⟩ := h.array
    refine (h.queue.lift inputs).same fun x hit => ?_
    exact stays v (by
      rcases List.mem_cons.mp inArray with rfl | inArray
      · exact .tail _ (.head _)
      · exact .tail _ (.tail _ (.tail _ inArray))) x (piece x hit)
  · refine ((stays _ (.tail _ (.tail _ (.head _)))).read ?_).trans h.chain
    exact show Part (E.site.sp + 232#64, 8) (E.site.sp + 232#64, 24) by region
  · refine ((stays _ (.tail _ (.tail _ (.head _)))).read ?_).trans h.flags
    exact show Part (E.site.sp + 248#64, 4) (E.site.sp + 232#64, 24) by region
  · rw [stored] at one
    by_cases eq : K' = o.block.header.hash
    · rw [eq, Function.update_self] at one
      cases one
      exact .inr ⟨o, waits, rfl, eq.symm⟩
    · rw [Function.update_of_ne eq] at one
      exact h.only K' B one
  · by_cases eq : K' = o.block.header.hash
    · subst eq
      have same := (h.pool _ _ pooled).symm.trans one
      cases same
      rw [stored, Function.update_self]
    · rw [Function.update_of_ne eq] at gone
      exact old K' B (h.gone K' x B one gone)
  · rcases List.mem_cons.mp mem with rfl | mem
    · rw [stored, Function.update_self]
      exact Option.some_ne_none _
    obtain ⟨B, one⟩ := Option.ne_none_iff_exists'.mp (h.queued K' mem)
    rw [old K' B one]
    exact Option.some_ne_none _
  · by_cases eq : K' = o.block.header.hash
    · exact .inl (eq ▸ .head _)
    have before : K' = E.hash ∨ ∃ a ∈ E.waiting,
        c.stored a.block.header.hash = some a.block ∧ K' = a.block.header.hash := by
      refine due.imp_right fun ⟨a, mem, one, same⟩ => ⟨a, mem, ?_, same⟩
      rwa [stored, Function.update_of_ne fun hashes => eq (same.trans hashes)] at one
    rcases h.waiting K' before with mem | free
    · exact .inl (List.mem_cons_of_mem _ mem)
    · exact .inr fun K'' x B one => free K'' x B (less K'' (x, B) one)

end BtcLean.Impl.ISA.RV64.Chain
