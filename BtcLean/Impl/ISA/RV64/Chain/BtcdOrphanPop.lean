import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanLookup
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic

/-!
  # btcd's processOrphans takes the next hash from its array

  Checked claims:
  * `leads_orphanPop`: if the array is empty, the function returns without an error. Else it takes
    the first hash out of the array and goes on with the loop over the orphans.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {E : OrphanEntry}
  {S : Given} {H : HoldSite} {A ms os : List (Word × Nat)} {s : BestStore} {t d g w p : Word}
  {W : Word → Word} {c : CoinState} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {k count nodes e cap n : Nat} {P : Orphans}
  {es : List Orphan} {Ks : List Hash256} {q u : Nat → Word} {m : Memory} {Z : SetView}
  {times : Nat → Prop}

/-- The step of a slice to its second element. It does not move if no element is left. -/
private theorem next_element (small : n < 2 ^ 32) :
    (0#64 - BitVec.ofNat 64 n).sshiftRight 63 &&& 8#64 = if n = 0 then 0#64 else 8#64 := by
  split
  next none =>
    subst none
    rfl
  next more =>
    have general (x : Word) (low : x < 0x100000000#64) (some : x ≠ 0#64) :
        (0#64 - x).sshiftRight 63 &&& 8#64 = 8#64 := by
      bv_decide
    refine general _ ?_ ?_
    · rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact small
    · intro zero
      have := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact more this

set_option maxRecDepth 65536 in
/-- The function returns, or it takes the first hash of the array. -/
theorem leads_orphanPop (fixed : OrphanFixed G V C O E d g w Z times u)
    (h : OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks Ks q m)
    (at_ : q 2 = E.site.sp) (self : q 10 = E.site.b) (ptr : q 5 = p)
    (len : q 6 = BitVec.ofNat 64 Ks.length) (room : q 7 = BitVec.ofNat 64 cap)
    (next : ∀ (H' : HoldSite) (q' : Nat → Word) (heap : Memory) (p' a : Word) (K : Hash256)
      (Ks' : List Hash256), Ks = K :: Ks' →
      OrphanLoop G V C O E S H' A s t W c f T ms os k P es count nodes e p' (cap - 1) Ks'
        (K :: Ks') q' heap →
      q' 2 = E.site.sp → q' 27 = G.thread → q' 10 = E.site.b → q' 9 = p' →
      q' 5 = BitVec.ofNat 64 Ks'.length → q' 7 = BitVec.ofNat 64 (cap - 1) → q' 6 = 0#64 →
      q' 13 = a → Text G S a K.bytes → readLE heap (E.site.sp + 112#64) 8 = a →
      Leads G.p G.lib ⟨0x2e9e40#64, q', heap⟩ (orphanReturn G V C O E u)) :
    Leads G.p G.lib ⟨0x2e9df8#64, q, m⟩ (orphanReturn G V C O E u) := by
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
  have deep := fixed.deep
  rw [← sp] at at_
  set F := orphanFrame E.site.sp E.site.b ++ (A ++ es.map Orphan.field) with frameF
  have part {u : Word × Nat} (mem : u ∈ orphanFrame H.sp E.site.b) : u ∈ F :=
    List.mem_append_left _ (sp ▸ mem)
  cases Ks with
  | nil =>
    have cover : Covered [(H.sp + 8#64, 40)] F := fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, part (.tail _ (.head _)), .refl⟩
    have link : readLE m H.sp 8 = E.ret := by
      rw [sp]
      exact h.link
    hold_facts
    go_run
    rw [show E.ret &&& 18446744073709551614#64 = E.ret from
      BtcLean.Impl.ISA.Symbolic.even_target _ fixed.even]
    refine Leads.done (h.done fixed (o := ⟨E.ret, _, m⟩) fixed.ret.symm ?top ?thread rfl
      (.inl ⟨rfl, rfl, fun K x B got => ?_⟩))
    case top =>
      change H.sp + 224#64 = u 2
      rw [sp]
      exact fixed.top.symm
    case thread =>
      change q 27 = u 27
      exact thread.trans fixed.thread.symm
    have free (K' : Hash256) (due : K' = E.hash ∨ ∃ a ∈ E.waiting,
        c.stored a.block.header.hash = some a.block ∧ K' = a.block.header.hash) :
        B.header.prevBlockHash ≠ K' :=
      (h.waiting K' due).resolve_left (fun mem => nomatch mem) K x B got
    exact ⟨free _ (.inl rfl), fun a mem one => free _ (.inr ⟨a, mem, one, rfl⟩)⟩
  | cons K Ks =>
    have own := h.queue.own
    have small := h.queue.small
    have fits : Ks.length + 1 ≤ cap := h.queue.le
    obtain ⟨v, inArray, piece⟩ := h.array
    have inF : v ∈ F := by
      rcases List.mem_cons.mp inArray with rfl | inArray
      · exact part (sp ▸ .tail _ (.tail _ (.tail _ (.head _))))
      · exact List.mem_append_right _ (List.mem_append_left _ inArray)
    have cover : Covered [(H.sp + 48#64, 96), (H.sp + 8#64, 40), (p, 8 * cap),
        (H.sp + 8#64, 8)] F := fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact ⟨_, part (.tail _ (.tail _ (.head _))), .refl⟩
      · exact ⟨_, part (.tail _ (.head _)), .refl⟩
      · exact ⟨v, inF, piece⟩
      · exact ⟨_, part (.tail _ (.head _)), by region⟩
    have first : Owned G.p.readable G.p.writable 8 (p, 8) :=
      owned_prefix (k := 8) (al := 8) own (by omega) (by decide)
    have test : BitVec.ofNat 64 (Ks.length + 1) ≠ 0#64 := fun zero => by
      have := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact Nat.succ_ne_zero _ this
    have less : BitVec.ofNat 64 cap + 18446744073709551615#64 = BitVec.ofNat 64 (cap - 1) := by
      rw [show cap = (cap - 1) + 1 by omega, Nat.add_sub_cancel, BitVec.ofNat_add,
        BitVec.add_assoc]
      exact BitVec.add_zero _
    change q 6 = BitVec.ofNat 64 (Ks.length + 1) at len
    have whole : F.Pairwise Apart := run.apart.tail.tail.tail
    have locals : Apart v (H.sp + 48#64, 96) := by
      have inFrame : (E.site.sp + 48#64, 96) ∈ orphanFrame E.site.sp E.site.b :=
        .tail _ (.tail _ (.head _))
      rcases List.mem_cons.mp inArray with rfl | inArray
      · rw [sp]
        exact (show Apart (E.site.sp + 144#64, 80) (E.site.sp + 48#64, 96) by region)
      · rw [sp]
        exact ((List.pairwise_append.mp whole).2.2 _ inFrame v
          (List.mem_append_left _ inArray)).symm
    have away : ∀ z ∈ [(H.sp, 8), (H.sp + 232#64, 24), (E.site.b + 124#64, 24)]
        ++ es.map Orphan.field, z ∈ F ∧ Apart v z ∧ Apart (H.sp + 48#64, 96) z := by
      intro z mem
      have parts := List.pairwise_append.mp whole
      have frameApart := parts.1
      simp only [orphanFrame, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at frameApart
      obtain ⟨⟨-, ra₁, ra₂, -, -⟩, ⟨-, -, -, -, -⟩, ⟨-, low, -, lock₁⟩, ⟨last, -, lock₂⟩, -⟩ :=
        frameApart
      rw [← sp] at ra₁ ra₂ low lock₁ last lock₂
      have inside : (H.sp + 144#64, 80) ∈ orphanFrame E.site.sp E.site.b :=
        sp ▸ .tail _ (.tail _ (.tail _ (.head _)))
      have middle : (H.sp + 48#64, 96) ∈ orphanFrame E.site.sp E.site.b :=
        sp ▸ .tail _ (.tail _ (.head _))
      rcases List.mem_append.mp mem with mem | mem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        have inFrame : z ∈ orphanFrame E.site.sp E.site.b := by
          rcases mem with rfl | rfl | rfl
          · exact sp ▸ .head _
          · exact sp ▸ .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
          · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        refine ⟨List.mem_append_left _ inFrame, ?_, ?_⟩
        · rcases List.mem_cons.mp inArray with rfl | inArray
          · rw [← sp]
            rcases mem with rfl | rfl | rfl
            · exact ra₂.symm
            · exact last
            · exact lock₂
          · exact (parts.2.2 z inFrame v (List.mem_append_left _ inArray)).symm
        · rcases mem with rfl | rfl | rfl
          · exact ra₁.symm
          · exact low
          · exact lock₁
      · have inRest : z ∈ A ++ es.map Orphan.field := List.mem_append_right _ mem
        refine ⟨List.mem_append_right _ inRest, ?_, parts.2.2 _ middle z inRest⟩
        rcases List.mem_cons.mp inArray with rfl | inArray
        · rw [← sp]
          exact parts.2.2 _ inside z inRest
        · exact (List.pairwise_append.mp parts.2.1).2.2 v inArray z mem
    have head : Part (p, 8) v := (show Part (p, 8) (p, 8 * cap) by region).trans piece
    have finish (q₁ : Nat → Word) (heap₁ : Memory)
        (run₁ : HoldRun G V C S H F [] s t (C.after c.chain).headers W c E.depth e q₁ heap₁)
        (kept : Spares F [] m heap₁) (codes₁ : ProcessCode G C O heap₁) (h₅ : q₁ 5 = p)
        (h₆ : q₁ 6 = BitVec.ofNat 64 (Ks.length + 1)) (h₇ : q₁ 7 = BitVec.ofNat 64 (cap - 1))
        (h₉ : q₁ 9 = (if cap - 1 = 0 then 0#64 else 8#64) + p) (h₁₀ : q₁ 10 = E.site.b)
        (h₁₃ : q₁ 13 = readLE m p 8) :
        Leads G.p G.lib ⟨0x2e9e24#64, q₁, heap₁⟩ (orphanReturn G V C O E u) := by
      have code := codes₁.block
      have jumps := codes₁.best.jumps
      have top₁ := run₁.top
      have thread₁ := run₁.thread
      replace run := run₁
      hold_facts
      go_run 184
      set a := readLE m p 8 with popped
      set heap₂ := Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap₁ (H.sp + 112#64) a) p 0#64
        with written
      rw [show BitVec.ofNat 64 (Ks.length + 1) + 18446744073709551615#64 =
          BitVec.ofNat 64 Ks.length by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        exact BitVec.add_zero _]
      set q₃ := Btcd.RiscV.put (Btcd.RiscV.put q₁ 6 0#64) 5 (BitVec.ofNat 64 Ks.length) with regs
      have stays (z : Word × Nat)
          (mem : z ∈ [(H.sp, 8), (H.sp + 232#64, 24), (E.site.b + 124#64, 24)]
            ++ es.map Orphan.field) : Same z m heap₂ := fun y hit => by
        obtain ⟨inF, apart, stack⟩ := away z mem
        have slot : Apart (H.sp + 112#64, 8) z :=
          stack.mono (show Part (H.sp + 112#64, 8) (H.sp + 48#64, 96) by region)
        refine (same_store (same_store same_refl slot _)
          (fun w one other => apart w (head w one) other) _ y hit).trans
          (kept z inF y hit (outside_iff.mpr fun _ mem => nomatch mem))
      have run₃ := run₁.scratch lib coins (q' := q₃) (m' := heap₂)
        (show Changes F heap₁ heap₂ by
          rw [written]
          hold_stores) rfl rfl
      have fields : ∀ o ∈ es, Same o.field m heap₂ := fun o mem =>
        stays _ (List.mem_append_right _ (List.mem_map_of_mem mem))
      have lock : Same (H.b + 124#64, 24) m heap₂ := by
        rw [h.site.1]
        exact stays _ (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
      have state := h.state.step lib (h.site.1.symm ▸ fixed.orphans) run₃ fields lock
      have rest : Same (p + 8#64, 8 * (cap - 1)) m heap₂ := fun y hit => by
        have inArray' : Part (p + 8#64, 8 * (cap - 1)) (p, 8 * cap) := by
          have := Part.at_ (s := (p, 8 * cap)) 8#64 (8 * (cap - 1)) (by
            change 8 + 8 * (cap - 1) ≤ 8 * cap
            omega)
          exact this
        have inV := inArray'.trans piece y hit
        have behind : Apart (p, 8) (p + 8#64, 8 * (cap - 1)) := fun z one two => by
          change (z - p).toNat < 8 at one
          change (z - (p + 8#64)).toNat < 8 * (cap - 1) at two
          bv_omega
        have slot : ¬Hits (H.sp + 112#64, 8) y := fun one =>
          locals y inV ((show Part (H.sp + 112#64, 8) (H.sp + 48#64, 96) by region) y one)
        have first' : ¬Hits (p, 8) y := fun one => behind y one hit
        refine (same_store (r := (y, 1)) (same_store same_refl (fun w one other => ?_) _)
          (fun w one other => ?_) _ y (by simp [Hits])).trans
          (kept v inF y inV (outside_iff.mpr fun _ mem => nomatch mem))
        · obtain rfl : w = y := by
            simp only [Hits] at other
            bv_omega
          exact slot one
        · obtain rfl : w = y := by
            simp only [Hits] at other
            bv_omega
          exact first' one
      have queue : HashQueue G S heap₂ (p + if cap - 1 = 0 then 0#64 else 8#64) (cap - 1) Ks :=
        h.queue.pop rest
      have loop : OrphanLoop G V C O E S { H with base := heap₂ } A s t W c f T ms os k P es count
          nodes e (p + if cap - 1 = 0 then 0#64 else 8#64) (cap - 1) Ks (K :: Ks) q₃ heap₂ :=
        { state := state
          site := h.site
          next := h.next
          alive := h.alive
          news := h.news
          code := codes₁
          queue := queue
          array := by
            obtain ⟨v', one, piece'⟩ : ∃ v' ∈ (E.site.sp + 144#64, 80) :: A,
                Part (p, 8 * cap) v' := ⟨v, inArray, piece⟩
            refine ⟨v', one, ?_⟩
            split
            next last =>
              intro y hit
              rw [last] at hit
              exact absurd hit (Nat.not_lt_zero _)
            next more =>
              have := Part.at_ (s := (p, 8 * cap)) 8#64 (8 * (cap - 1)) (by
                change 8 + 8 * (cap - 1) ≤ 8 * cap
                omega)
              exact Part.trans this piece'
          link := by
            rw [← sp]
            refine ((stays _ (.head _)).read .refl).trans ?_
            rw [sp]
            exact h.link
          chain := by
            rw [← sp]
            refine ((stays _ (.tail _ (.head _))).read (show Part (H.sp + 232#64, 8)
              (H.sp + 232#64, 24) by region)).trans ?_
            rw [sp]
            exact h.chain
          flags := by
            rw [← sp]
            refine ((stays _ (.tail _ (.head _))).read (show Part (H.sp + 248#64, 4)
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
          queued := h.queued
          few := h.few
          waiting := h.waiting }
      have zero : readLE heap₂ (H.sp + 112#64) 8 = a := by
        have apart : Apart (p, 8) (H.sp + 112#64, 8) := fun w one other =>
          locals w (head w one)
            ((show Part (H.sp + 112#64, 8) (H.sp + 48#64, 96) by region) w other)
        refine ((same_store (same_refl (r := (H.sp + 112#64, 8))) apart 0#64).read .refl).trans ?_
        simp only [readMemory]
      refine next _ q₃ heap₂ _ a K Ks rfl loop (top₁.trans sp) thread₁ h₁₀
        (h₉.trans (BitVec.add_comm _ _)) rfl h₇ rfl h₁₃
        (h.queue.items 0 K rfl |> fun text => by
          rwa [show p + BitVec.ofNat 64 (8 * 0) = p from BitVec.add_zero p] at text) ?_
      rw [← sp]
      exact zero
    hold_facts
    go_run
    rw [ite_eq_right test]
    go_run
    rw [less, next_element (by omega)]
    by_cases off : readLE m (11123968#64) 4 = 0#64
    · rw [ite_eq_left off]
      refine finish _ m (run.scratch lib coins (fun _ _ => rfl) rfl rfl) (fun _ _ _ _ _ => rfl)
        codes ptr len rfl rfl self rfl
    · rw [ite_eq_right off]
      go_run
      refine HoldRun.barrier run lib coins (Runtime.barrier1 rt) (fun w one => ?args) rfl rfl
        (by omega) (by decide : (3055136#64 : Word).toNat % 2 = 0)
        fun q₂ heap₂ keeps own spot run₂ spares frozen => ?_
      case args =>
        obtain rfl := List.mem_singleton.mp one
        exact ⟨_, part (.tail _ (.head _)), by region⟩
      change Leads G.p G.lib ⟨3055136#64, q₂, heap₂⟩ (orphanReturn G V C O E u)
      have codes₂ := codes.frozen frozen
      clear code jumps codes
      have code := codes₂.block
      have jumps := codes₂.best.jumps
      replace run := run₂
      hold_facts
      go_run 156
      have stores : Changes [(q₂ 24, 8)] heap₂
          (Btcd.RiscV.storeLE 8 heap₂ (q₂ 24) (readLE m p 8)) := by
        region
      refine finish q₂ _ ((run.scratched lib coins spot stores).scratch lib coins
          (fun _ _ => rfl) rfl rfl)
        (fun r mem y hit off => (run.spared spot stores r mem y hit off).trans
          (spares r mem y hit off)) codes₂ ((keeps 5 (by decide)).trans ptr)
        ((keeps 6 (by decide)).trans len) (keeps 7 (by decide)) (keeps 9 (by decide))
        ((keeps 10 (by decide)).trans self) (keeps 13 (by decide))

end BtcLean.Impl.ISA.RV64.Chain
