import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanLookup
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic

/-!
  # btcd's processOrphans puts the hash of an accepted block in its array

  Checked claims:
  * `leads_orphanStore`: the function puts the hash behind the hashes of the array and goes on with
    the loop over the orphans.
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
/-- The function appends the hash at `x`. The array has room for it. -/
theorem leads_orphanStore (fixed : OrphanFixed G V C O E d g w Z times u)
    {K new : Hash256} {a x : Word}
    (h : OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks
      (new :: K :: Ks) q m)
    (fits : Ks.length < cap) (at_ : q 2 = E.site.sp) (a₀ : q 10 = p)
    (a₁ : q 11 = BitVec.ofNat 64 (Ks.length + 1)) (a₂ : q 12 = BitVec.ofNat 64 cap)
    (zero : readLE m (E.site.sp + 96#64) 8 = 0#64) (slot : readLE m (E.site.sp + 112#64) 8 = a)
    (hash : readLE m (E.site.sp + 120#64) 8 = x) (text : Text G S x new.bytes)
    (next : ∀ (H' : HoldSite) (q' : Nat → Word) (heap : Memory),
      OrphanLoop G V C O E S H' A s t W c f T ms os k P es count nodes e p cap (Ks ++ [new])
        (K :: (Ks ++ [new])) q' heap →
      q' 2 = E.site.sp → q' 27 = G.thread → q' 10 = E.site.b → q' 9 = p →
      q' 5 = BitVec.ofNat 64 (Ks.length + 1) → q' 7 = BitVec.ofNat 64 cap → q' 6 = 0#64 →
      q' 13 = a → readLE heap (E.site.sp + 112#64) 8 = a →
      Leads G.p G.lib ⟨0x2e9e40#64, q', heap⟩ (orphanReturn G V C O E u)) :
    Leads G.p G.lib ⟨0x2e9f7c#64, q, m⟩ (orphanReturn G V C O E u) := by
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
  rw [← sp] at at_ zero slot hash
  have chain : readLE m (H.sp + 232#64) 8 = E.site.b := by
    rw [sp]
    exact h.chain
  set F := orphanFrame E.site.sp E.site.b ++ (A ++ es.map Orphan.field) with frameF
  have part {u : Word × Nat} (mem : u ∈ orphanFrame H.sp E.site.b) : u ∈ F :=
    List.mem_append_left _ (sp ▸ mem)
  obtain ⟨v, inArray, piece⟩ := h.array
  have inF : v ∈ F := by
    rcases List.mem_cons.mp inArray with rfl | inArray
    · exact part (sp ▸ .tail _ (.tail _ (.tail _ (.head _))))
    · exact List.mem_append_right _ (List.mem_append_left _ inArray)
  have cover : Covered [(H.sp + 48#64, 96), (H.sp + 8#64, 40), (p, 8 * cap)] F :=
    fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact ⟨_, part (.tail _ (.tail _ (.head _))), .refl⟩
      · exact ⟨_, part (.tail _ (.head _)), .refl⟩
      · exact ⟨v, inF, piece⟩
  have own := h.queue.own
  have small := h.queue.small
  have element : Owned G.p.readable G.p.writable 8 (p + BitVec.ofNat 64 (8 * Ks.length), 8) := by
    refine ⟨⟨?_, own.read.field (8 * Ks.length) 8 (by change _ ≤ 8 * cap; omega)⟩,
      own.write.field (8 * Ks.length) 8 (by change _ ≤ 8 * cap; omega)⟩
    have aligned := own.aligned
    change p.toNat % 8 = 0 at aligned
    change (p + BitVec.ofNat 64 (8 * Ks.length)).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have place : (BitVec.ofNat 64 (Ks.length + 1) + 18446744073709551615#64) <<< 3 + p =
      p + BitVec.ofNat 64 (8 * Ks.length) := by
    rw [show BitVec.ofNat 64 (Ks.length + 1) + 18446744073709551615#64 =
        BitVec.ofNat 64 Ks.length by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      exact BitVec.add_zero _,
      BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_comm, BitVec.ofNat_mul, BitVec.mul_comm]
    rfl
  have deep := fixed.deep
  have whole : F.Pairwise Apart := run.apart.tail.tail.tail
  have parts := List.pairwise_append.mp whole
  have away : ∀ x ∈ [(H.sp, 8), (H.sp + 48#64, 96), (H.sp + 232#64, 24), (E.site.b + 124#64, 24)]
      ++ es.map Orphan.field, x ∈ F ∧ Apart v x := fun x mem => by
    have frameApart := parts.1
    simp only [orphanFrame, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at frameApart
    obtain ⟨⟨-, -, ra₁, -, -⟩, ⟨-, -, -, -, -⟩, ⟨low, mid, -, lock₁⟩, ⟨last, -, lock₂⟩, -⟩ :=
      frameApart
    rw [← sp] at ra₁ low mid lock₁ last lock₂
    have inside : (H.sp + 144#64, 80) ∈ orphanFrame E.site.sp E.site.b :=
      sp ▸ .tail _ (.tail _ (.tail _ (.head _)))
    rcases List.mem_append.mp mem with mem | mem
    · have inFrame : x ∈ orphanFrame E.site.sp E.site.b := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl
        · exact sp ▸ .head _
        · exact sp ▸ .tail _ (.tail _ (.head _))
        · exact sp ▸ .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
        · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      refine ⟨List.mem_append_left _ inFrame, ?_⟩
      rcases List.mem_cons.mp inArray with rfl | inArray
      · rw [← sp]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl
        · exact ra₁.symm
        · exact low.symm
        · exact last
        · exact lock₂
      · exact (parts.2.2 x inFrame v (List.mem_append_left _ inArray)).symm
    · have inRest : x ∈ A ++ es.map Orphan.field := List.mem_append_right _ mem
      refine ⟨List.mem_append_right _ inRest, ?_⟩
      rcases List.mem_cons.mp inArray with rfl | inArray
      · rw [← sp]
        exact parts.2.2 _ inside x inRest
      · exact (List.pairwise_append.mp parts.2.1).2.2 v inArray x mem
  have inElement : Part (p + BitVec.ofNat 64 (8 * Ks.length), 8) v :=
    (element_part p small fits).trans piece
  have finish (q₁ : Nat → Word) (heap₁ : Memory)
      (run₁ : HoldRun G V C S H F [] s t (C.after c.chain).headers W c E.depth e q₁ heap₁)
      (kept : Spares F [] m heap₁) (codes₁ : ProcessCode G C O heap₁) (h₆ : q₁ 6 = p +
        BitVec.ofNat 64 (8 * Ks.length)) (h₇ : q₁ 7 = x) (h₁₀ : q₁ 10 = p)
      (h₁₁ : q₁ 11 = BitVec.ofNat 64 (Ks.length + 1)) (h₁₂ : q₁ 12 = BitVec.ofNat 64 cap) :
      Leads G.p G.lib ⟨0x2e9fa8#64, q₁, heap₁⟩ (orphanReturn G V C O E u) := by
    have code := codes₁.block
    have jumps := codes₁.best.jumps
    have top₁ := run₁.top
    have thread₁ := run₁.thread
    replace run := run₁
    hold_facts
    go_run 548
    go_run 184
    set heap₂ := Btcd.RiscV.storeLE 8 heap₁ (p + BitVec.ofNat 64 (8 * Ks.length)) x with written
    have stays (z : Word × Nat)
        (mem : z ∈ [(H.sp, 8), (H.sp + 48#64, 96), (H.sp + 232#64, 24), (E.site.b + 124#64, 24)]
          ++ es.map Orphan.field) : Same z m heap₂ := fun y hit => by
      obtain ⟨inF, apart⟩ := away z mem
      refine (same_store same_refl (fun w one other => apart w (inElement w one) other) x y
        hit).trans (kept z inF y hit (outside_iff.mpr fun _ mem => nomatch mem))
    have zero₂ : readLE heap₂ (H.sp + 96#64) 8 = 0#64 :=
      ((stays _ (.tail _ (.head _))).read (by region)).trans zero
    have slot₂ : readLE heap₂ (H.sp + 112#64) 8 = a :=
      ((stays _ (.tail _ (.head _))).read (by region)).trans slot
    have chain₂ : readLE heap₂ (H.sp + 232#64) 8 = E.site.b :=
      ((stays _ (.tail _ (.tail _ (.head _)))).read (by region)).trans chain
    rw [zero₂, slot₂, chain₂]
    set q₃ := Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put
      (Btcd.RiscV.put (Btcd.RiscV.put q₁ 13 a) 10 E.site.b) 9 p) 8 0#64) 7 (BitVec.ofNat 64 cap))
      6 0#64) 5 (BitVec.ofNat 64 (Ks.length + 1)) with regs
    have run₃ := run₁.scratch lib coins (q' := q₃) (m' := heap₂)
      (show Changes F heap₁ heap₂ by
        rw [written]
        hold_stores) rfl rfl
    have perm : (K :: (Ks ++ [new])).Perm (new :: K :: Ks) :=
      List.perm_append_singleton new (K :: Ks)
    have fields : ∀ o ∈ es, Same o.field m heap₂ := fun o mem =>
      stays _ (List.mem_append_right _ (List.mem_map_of_mem mem))
    have lock : Same (H.b + 124#64, 24) m heap₂ := by
      rw [h.site.1]
      exact stays _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have state := h.state.step lib (h.site.1.symm ▸ fixed.orphans) run₃ fields lock
    have queue : HashQueue G S heap₂ p cap (Ks ++ [new]) := by
      refine h.queue.push fits (by
        rw [written]
        simp only [readMemory, BitVec.ushiftRight_zero, BitVec.setWidth_eq]) (fun y hit => ?_) text
      have low : Part (p, 8 * Ks.length) v :=
        (show Part (p, 8 * Ks.length) (p, 8 * cap) by region).trans piece
      have inF : v ∈ F := (away (H.sp, 8) (.head _)).1 |> fun _ => by
        rcases List.mem_cons.mp inArray with rfl | inArray
        · exact part (sp ▸ .tail _ (.tail _ (.tail _ (.head _))))
        · exact List.mem_append_right _ (List.mem_append_left _ inArray)
      have behind : Apart (p + BitVec.ofNat 64 (8 * Ks.length), 8) (p, 8 * Ks.length) :=
        fun z one two => by
          change (z - (p + BitVec.ofNat 64 (8 * Ks.length))).toNat < 8 at one
          change (z - p).toNat < 8 * Ks.length at two
          have := h.queue.small
          bv_omega
      refine (same_store same_refl behind x y hit).trans
        (kept v inF y (low y hit) (outside_iff.mpr fun _ mem => nomatch mem))
    have loop : OrphanLoop G V C O E S { H with base := heap₂ } A s t W c f T ms os k P es count
        nodes e p cap (Ks ++ [new]) (K :: (Ks ++ [new])) q₃ heap₂ :=
      { state := state
        site := h.site
        next := h.next
        alive := h.alive
        news := h.news
        code := codes₁
        queue := queue
        array := h.array
        link := by
          rw [← sp]
          refine ((stays _ (.head _)).read .refl).trans ?_
          rw [sp]
          exact h.link
        chain := by
          rw [← sp]
          exact chain₂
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
        cost := h.cost
        queued := fun K' mem => h.queued K' (perm.mem_iff.mp mem)
        few := by
          rw [perm.length_eq]
          exact h.few
        waiting := fun K' due => (h.waiting K' due).imp perm.mem_iff.mpr id }
    refine next _ q₃ heap₂ loop (top₁.trans sp) thread₁ rfl rfl rfl rfl rfl rfl ?_
    rw [← sp]
    exact slot₂
  hold_facts
  go_run
  rw [place]
  by_cases off : readLE m (11123968#64) 4 = 0#64
  · rw [ite_eq_left off]
    go_run 544
    refine finish _ m (run.scratch lib coins (fun _ _ => rfl) rfl rfl) (fun _ _ _ _ _ => rfl) codes
      ?_ ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · exact a₀
    · exact a₁
    · exact a₂
  · rw [ite_eq_right off]
    go_run
    refine HoldRun.barrier run lib coins (Runtime.barrier2 rt) (fun w one => ?args) rfl rfl
      (by omega) (by go_side) fun q₂ heap₂ keeps own spot run₂ spares frozen => ?_
    case args =>
      obtain rfl := List.mem_singleton.mp one
      exact ⟨_, part (.tail _ (.head _)), by region⟩
    change Leads G.p G.lib ⟨3055518#64, q₂, heap₂⟩ (orphanReturn G V C O E u)
    have codes₂ := codes.frozen frozen
    clear code jumps codes
    have code := codes₂.block
    have jumps := codes₂.best.jumps
    replace run := run₂
    have hash₂ : readLE heap₂ (H.sp + 120#64) 8 = x := by
      refine Eq.trans ?_ hash
      exact (show Same (H.sp + 120#64, 8) m heap₂ from fun y hit =>
        spares (H.sp + 48#64, 96) (part (.tail _ (.tail _ (.head _)))) y
          ((show Part (H.sp + 120#64, 8) (H.sp + 48#64, 96) by region) y hit)
          (outside_iff.mpr fun _ mem => nomatch mem)).read .refl
    hold_facts
    go_run 544
    have stores : Changes [(q₂ 24, 16)] heap₂ (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap₂
        (q₂ 24) x) (q₂ 24 + 8#64) (readLE m (p + BitVec.ofNat 64 (8 * Ks.length)) 8)) := by
      region
    refine finish (Btcd.RiscV.put q₂ 7 x) _
      ((run.scratched lib coins spot stores).scratch lib coins (fun _ _ => rfl) rfl rfl)
      (fun r mem y hit off =>
        (run.spared spot stores r mem y hit off).trans (spares r mem y hit off)) codes₂
      (keeps 6 (by decide)) rfl ((keeps 10 (by decide)).trans a₀)
      ((keeps 11 (by decide)).trans a₁) ((keeps 12 (by decide)).trans a₂)

end BtcLean.Impl.ISA.RV64.Chain
