import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanStore
import BtcLean.Impl.ISA.RV64.Chain.HoldMemory

/-!
  # btcd's processOrphans makes room for the hash of an accepted block

  Checked claims:
  * `leads_orphanAppend`: the function appends the hash of an accepted block to its array, in a
    new array if the old one is full, and goes on with the loop over the orphans.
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
/-- The function appends the hash at `x`. -/
theorem leads_orphanAppend (fixed : OrphanFixed G V C O E d g w Z times u)
    {K new : Hash256} {a x : Word}
    (h : OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks
      (new :: K :: Ks) q m)
    (spare : es.length * E.unit G O + (G.fee + 32 * (2 * E.waiting.length + 2)) ≤ e)
    (at_ : q 2 = E.site.sp)
    (len : readLE m (E.site.sp + 80#64) 8 = BitVec.ofNat 64 Ks.length)
    (room : readLE m (E.site.sp + 88#64) 8 = BitVec.ofNat 64 cap)
    (zero : readLE m (E.site.sp + 96#64) 8 = 0#64) (ptr : readLE m (E.site.sp + 104#64) 8 = p)
    (slot : readLE m (E.site.sp + 112#64) 8 = a) (hash : readLE m (E.site.sp + 120#64) 8 = x)
    (text : Text G S x new.bytes)
    (next : ∀ (H' : HoldSite) (A' : List (Word × Nat)) (e' : Nat) (q' : Nat → Word)
      (heap : Memory) (p' : Word) (cap' : Nat),
      OrphanLoop G V C O E S H' A' s t W c f T ms os k P es count nodes e' p' cap' (Ks ++ [new])
        (K :: (Ks ++ [new])) q' heap →
      q' 2 = E.site.sp → q' 27 = G.thread → q' 10 = E.site.b → q' 9 = p' →
      q' 5 = BitVec.ofNat 64 (Ks.length + 1) → q' 7 = BitVec.ofNat 64 cap' → q' 6 = 0#64 →
      q' 13 = a → readLE heap (E.site.sp + 112#64) 8 = a →
      Leads G.p G.lib ⟨0x2e9e40#64, q', heap⟩ (orphanReturn G V C O E u)) :
    Leads G.p G.lib ⟨0x2e9f56#64, q, m⟩ (orphanReturn G V C O E u) := by
  have run := h.state.run
  have lib := fixed.libs.index
  have rt := fixed.libs.rt
  have coins : CoinLibrary G V C H.b := h.site.1.symm ▸ fixed.libs.coins
  have code := h.code.block
  have codes := h.code
  have jumps := h.code.best.jumps
  have sp : H.sp = E.site.sp := h.site.2.2.2
  have frame : Owned G.p.readable G.p.writable 8 (H.sp, 256) := sp ▸ fixed.frame
  have flag := rt.flag
  have thread := run.thread
  rw [← sp] at at_ len room zero ptr slot hash
  have few : Ks.length + 2 ≤ 2 * E.waiting.length + 1 := by
    have := h.few
    simp only [List.length_cons] at this
    omega
  have small := h.queue.small
  have fits := h.queue.le
  have many := fixed.few
  set F := orphanFrame E.site.sp E.site.b ++ (A ++ es.map Orphan.field) with frameF
  have part {u : Word × Nat} (mem : u ∈ orphanFrame H.sp E.site.b) : u ∈ F :=
    List.mem_append_left _ (sp ▸ mem)
  have cover : Covered [(H.sp + 48#64, 96), (H.sp + 8#64, 40)] F := fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_, part (.tail _ (.tail _ (.head _))), .refl⟩
    · exact ⟨_, part (.tail _ (.head _)), .refl⟩
  hold_facts
  go_run
  have test : (BitVec.ofNat 64 cap < BitVec.ofNat 64 Ks.length + 1#64) ↔ ¬Ks.length < cap := by
    rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change cap % 2 ^ 64 < (Ks.length % 2 ^ 64 + 1) % 2 ^ 64 ↔ _
    omega
  have asNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat]
    omega
  have after : (BitVec.ofNat 64 Ks.length + 1#64).toNat = Ks.length + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (Ks.length % 2 ^ 64 + 1) % 2 ^ 64 = _
    omega
  have word : BitVec.ofNat 64 Ks.length + 1#64 = BitVec.ofNat 64 (Ks.length + 1) :=
    (BitVec.ofNat_add Ks.length 1).symm
  rw [asNat, after, word]
  by_cases space : Ks.length < cap
  · rw [ite_eq_right (show ¬cap < Ks.length + 1 by omega)]
    go_run 500
    refine leads_orphanStore (a := a) fixed (h.regs lib coins ?top ?thread) space ?at_ ?base ?count
      ?cap
      ?zero ?slot ?hash text fun H' q' heap loop => ?done
    case done => exact next H' A e q' heap p cap loop
    case top => rfl
    case thread => rfl
    case at_ => exact at_.trans sp
    case base => rfl
    case count => rfl
    case cap => rfl
    case zero => exact sp ▸ zero
    case slot => exact sp ▸ slot
    case hash => exact sp ▸ hash
  rw [ite_eq_left (show cap < Ks.length + 1 by omega)]
  go_run
  have full : cap = Ks.length := by omega
  set r := Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put
    (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q 31 516184#64) 14 5374272#64) 13 1#64) 12
    (BitVec.ofNat 64 cap)) 11 (BitVec.ofNat 64 (Ks.length + 1))) 10 p) 5 (BitVec.ofNat 64 cap))
    1 3055484#64 with regs
  have run' : HoldRun G V C S H F [] s t (C.after c.chain).headers W c E.depth e r m :=
    run.scratch lib coins (fun _ _ => rfl) rfl rfl
  obtain ⟨v, inArray, piece⟩ := h.array
  have whole : F.Pairwise Apart := run.apart.tail.tail.tail
  have inF : v ∈ F := by
    rcases List.mem_cons.mp inArray with rfl | inArray
    · exact part (sp ▸ .tail _ (.tail _ (.tail _ (.head _))))
    · exact List.mem_append_right _ (List.mem_append_left _ inArray)
  have clear : Apart (H.sp + 8#64, 40) (p, 8 * cap) := by
    have quiet := orphan_quiet whole v (by
      rcases List.mem_cons.mp inArray with rfl | inArray
      · exact .tail _ (.head _)
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_left _ inArray))))))
    rw [sp]
    exact ((quiet _ (.head _)).mono piece).symm
  have shortEnough : G.fee + 4 * (8 * (cap + 1)) ≤ e := by omega
  have ready : Ready G S r m [(r 2 + 8#64, 40)] [(p, 8 * cap)] G.deep
      (G.fee + 4 * (8 * (cap + 1))) := by
    have top' : r 2 = H.sp := run'.top
    refine (run'.toHoldState.ready (rs := [(r 2 + 8#64, 40)]) (qs := [(p, 8 * cap)])
      (by decide : (3055484#64 : Word).toNat % 2 = 0) (fun w one => ?sub) (fun w one => ?use)
      (by have := fixed.deep; omega)
      shortEnough ⟨fun w one => ?apart, trivial⟩).known
    case sub =>
      obtain rfl := List.mem_singleton.mp one
      exact ⟨_, part (.tail _ (.head _)), by rw [top']; exact .refl⟩
    case use =>
      obtain rfl := List.mem_singleton.mp one
      exact ⟨v, inF, piece⟩
    case apart =>
      obtain rfl : w = (p, 8 * cap) := List.mem_singleton.mp one
      rw [top']
      exact clear
  have type : Within S.I (0x520140#64, 48) := h.news.elim fun _ news => news.more.within fixed.type
  have width : readLE S.start 0x520140#64 8 = 8#64 := h.news.elim fun _ news =>
    (news.more.read (fixed.type.part (show Part (0x520140#64, 8) (0x520140#64, 48) by
      region))).trans fixed.size
  have call := fixed.message.growSlice S r m 8 cap 1 cap 8 ready type width (by
      rw [full]
      rfl) rfl rfl (by omega) le_rfl (by omega) (by omega) (by omega) rfl rfl h.queue.own.toShown
  refine run'.growSized (size := fun q => 8 * (q 12).toNat) lib coins
    (out := fun q heap => ∃ cap', cap + 1 ≤ cap' ∧ cap' ≤ 3 * (cap + 1) + 8 ∧
      q 11 = BitVec.ofNat 64 (cap + 1) ∧ q 12 = BitVec.ofNat 64 cap' ∧
      Owned G.p.readable G.p.writable 8 (q 10, 8 * cap') ∧ Copy m heap (q 10) p (8 * cap))
    (call.mono fun _ back => back.imp fun q' heap ⟨cap', low, high, len', room', new, own, copy⟩ =>
      ?answer) ?wide shortEnough fun q₁ heap ⟨cap', low, high, len', room', own, copy⟩ run₁
      spares frozen => ?_
  case answer =>
    have size : (q' 12).toNat = cap' := by
      rw [room', BitVec.toNat_ofNat]
      omega
    exact ⟨by rwa [size], cap', low, high, len', room', own, copy⟩
  case wide =>
    intro w one
    obtain rfl := List.mem_singleton.mp one
    have top' : r 2 = H.sp := run'.top
    exact ⟨_, part (.tail _ (.head _)), by rw [top']; exact .refl⟩
  change Leads G.p G.lib ⟨3055484#64, q₁, heap⟩ (orphanReturn G V C O E u)
  have size : (q₁ 12).toNat = cap' := by
    rw [room', BitVec.toNat_ofNat]
    omega
  rw [size] at run₁
  have stays (z : Word × Nat)
      (mem : z ∈ [(H.sp, 8), (H.sp + 48#64, 96), (H.sp + 232#64, 24), (E.site.b + 124#64, 24)]
        ++ es.map Orphan.field) : Same z m heap := fun y hit => by
    have both : z ∈ F ∧ Apart z (H.sp + 8#64, 40) := by
      rcases List.mem_append.mp mem with mem | mem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl
        · exact ⟨part (.head _), by region⟩
        · exact ⟨part (.tail _ (.tail _ (.head _))), by region⟩
        · exact ⟨part (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by region⟩
        · have inFrame : (E.site.b + 124#64, 24) ∈ orphanFrame E.site.sp E.site.b :=
            .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
          refine ⟨List.mem_append_left _ inFrame, ?_⟩
          rw [sp]
          exact orphan_quiet whole _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) _
            (.head _)
      · have inRest : z ∈ A ++ es.map Orphan.field := List.mem_append_right _ mem
        refine ⟨List.mem_append_right _ inRest, ?_⟩
        rw [sp]
        exact orphan_quiet whole z (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ inRest))))) _
          (.head _)
    refine spares z both.1 y hit (outside_iff.mpr fun w one other => ?_)
    obtain rfl := List.mem_singleton.mp one
    have top' : r 2 = H.sp := run'.top
    rw [top'] at other
    exact both.2 y hit other
  set F' := orphanFrame E.site.sp E.site.b ++
    (((q₁ 10, 8 * cap') :: A) ++ es.map Orphan.field) with wider
  have order : F'.Perm ((q₁ 10, 8 * cap') :: F) := List.perm_middle
  have run₂ := (run₁.perm order).less (List.Sublist.refl _) (n' := [])
    (fun _ mem => nomatch mem) le_rfl
  have run₃ := run₁.less (List.sublist_cons_self _ F) (n' := []) (fun _ mem => nomatch mem) le_rfl
  have fields : ∀ o ∈ es, Same o.field m heap := fun o mem =>
    stays _ (List.mem_append_right _ (List.mem_map_of_mem mem))
  have lock : Same (H.b + 124#64, 24) m heap := by
    rw [h.site.1]
    exact stays _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have state := (h.state.step lib (h.site.1.symm ▸ fixed.orphans) run₃ fields lock).widen
    run₂.rebase fun x mem => order.mem_iff.mpr (.tail _ mem)
  have grown : HashQueue G S heap (q₁ 10) cap' Ks :=
    h.queue.move (by omega) (by omega) own (full ▸ copy)
  have loop : OrphanLoop G V C O E S { H with base := heap } ((q₁ 10, 8 * cap') :: A) s t W c f T
      ms os k P es count nodes (e - (G.fee + 4 * (8 * (cap + 1)))) (q₁ 10) cap' Ks
      (new :: K :: Ks) q₁ heap :=
    { state := state
      site := h.site
      next := h.next
      alive := h.alive
      news := h.news
      code := codes.frozen frozen
      queue := grown
      array := ⟨_, .tail _ (.head _), .refl⟩
      link := by
        rw [← sp]
        refine ((stays _ (.head _)).read .refl).trans ?_
        rw [sp]
        exact h.link
      chain := by
        rw [← sp]
        refine ((stays _ (.tail _ (.tail _ (.head _)))).read (show Part (H.sp + 232#64, 8)
          (H.sp + 232#64, 24) by region)).trans ?_
        rw [sp]
        exact h.chain
      flags := by
        rw [← sp]
        refine ((stays _ (.tail _ (.tail _ (.head _)))).read (show Part (H.sp + 248#64, 4)
          (H.sp + 232#64, 24) by region)).trans ?_
        rw [sp]
        exact h.flags
      stored := h.stored
      only := h.only
      pool := h.pool
      gone := h.gone
      sub := h.sub
      coins := h.coins
      size := h.size
      cost := by omega
      queued := h.queued
      few := h.few
      waiting := h.waiting }
  have locals (z : Word) (piece : Part (H.sp + z, 8) (H.sp + 48#64, 96)) :
      readLE heap (H.sp + z) 8 = readLE m (H.sp + z) 8 :=
    (stays _ (.tail _ (.head _))).read piece
  have zero' : readLE heap (E.site.sp + 96#64) 8 = 0#64 := by
    rw [← sp]
    exact (locals 96#64 (by region)).trans zero
  have slot' : readLE heap (E.site.sp + 112#64) 8 = a := by
    rw [← sp]
    exact (locals 112#64 (by region)).trans slot
  have hash' : readLE heap (E.site.sp + 120#64) 8 = x := by
    rw [← sp]
    exact (locals 120#64 (by region)).trans hash
  exact leads_orphanStore (a := a) fixed loop (by omega) (run₁.top.trans sp) rfl
    (by rw [len', full]) room' zero' slot' hash' text
    fun H' q' heap' loop' => next H' _ _ q' heap' _ _ loop'

end BtcLean.Impl.ISA.RV64.Chain
