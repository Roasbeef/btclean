import BtcLean.Impl.ISA.RV64.Chain.HoldMove
import BtcLean.Impl.ISA.X86.Chain.HoldUndo

/-!
  # Calls in a reorganization that change the best chain on x86-64

  Checked claims:
  * `HoldCall.move`: a call that changes the best chain may move its whole storage.
  * `HoldCall.remove`: `disconnectBlock` removes the last block from the best chain.
  * `HoldCall.connect`: `connectBlock` appends a block to the best chain.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CoinState CoinView Fresh Given IndexView same_all)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t pc g fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k T : Nat} {q : Nat → Word} {o : Flags}
  {m : Memory}
  {post : State → Prop} {out : (Nat → Word) → Memory → Prop} {B P : BtcLean.Block}

/-- A callee can start that changes the best chain. -/
theorem HoldCall.start_move {d j : Nat} (h : HoldCall G V C S H f n s t l W c depth e q m)
    (args : Covered [holdArgs H.sp] f) (small : j ≤ 56)
    (deep : d ≤ depth) (cheap : k ≤ e) :
    Ready G S q m [(q 4 + 8#64, j), (H.i + 24#64, 24), (H.i + 56#64, 8), (H.v, 32)]
      (s.status ++ s.moving) d k := by
  have first : Part (q 4 + 8#64, j) (holdArgs H.sp) := by
    rw [h.regs.top]
    region
  obtain ⟨one, two, three, -⟩ := h.fixed args
  have far {r : Word × Nat} (away : Away r [holdArgs H.sp]) : Apart (q 4 + 8#64, j) r :=
    fun x hit other => away _ (.head _) x other (first x hit)
  have rest := List.pairwise_cons.mp h.apart
  have rest' := List.pairwise_cons.mp rest.2
  refine h.start (qs := []) args (fun r mem => ?_) (fun _ mem => nomatch mem) (fun r mem =>
    (List.mem_append.mp mem).elim BestStore.status_sub BestStore.moving_sub) (fun r mem => ?_) deep
      cheap ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), first⟩
    · exact ⟨_, .head _, .refl⟩
    · exact ⟨_, .tail _ (.head _), .refl⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), .refl⟩
  · have near {r : Word × Nat} (away : Away r [holdArgs H.sp]) : Apart (H.sp, 8) r :=
      fun x hit other => away _ (.head _) x other
        ((show Part (H.sp, 8) (holdArgs H.sp) by region) x hit)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · rw [h.regs.top]
      region
    · exact near one
    · exact near two
    · exact near three
  · refine ⟨fun r mem => ?_, fun r mem => rest.1 r ?_, fun r mem => rest'.1 r ?_,
      fun _ mem => (nomatch mem), trivial⟩
    · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact far one
      · exact far two
      · exact far three
    · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      exact mem.imp_right .inl
    · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      exact .inl mem

/-- A call that changes the best chain may move its whole storage. -/
theorem HoldCall.move {j : Nat} (h : HoldCall G V C S H f n s t l W c depth e q m)
    (args : Covered [holdArgs H.sp] f) (small : j ≤ 56)
    (call : Leads G.p G.lib ⟨pc, q, o, m, fs⟩ (Returned G ⟨pc, q, o, m, fs⟩
      ([(q 4 + 8#64, j), (H.i + 24#64, 24), (H.i + 56#64, 8), (H.v, 32)] ++ s.moving) k out))
    (cheap : k ≤ e)
    (next : ∀ q' g' heap, out q' heap → HoldRegs G (H.sp + 8#64) q' →
      (∀ p cap hs cs t' l', MoveOut G.base V S H.i H.v s m heap p cap hs cs t' l' → l' ≠ [] →
        HoldState G.base V S H f n ⟨p, cap, s.status, ∅, hs, cs⟩ t' l' W depth (e - k)
          (holdRegs H.sp G.thread) heap) →
      Spares f [holdArgs H.sp] m heap → Frozen (user G.p) m heap →
      Leads G.p G.lib ⟨readLE m H.sp 8, q', g', heap, fs⟩ post) : Leads G.p G.lib ⟨pc, q, o, m, fs⟩
        post := by
  obtain ⟨w, inside, part⟩ := args _ (.head _)
  have first : Part (q 4 + 8#64, j) (holdArgs H.sp) := by
    rw [h.regs.top]
    region
  have sub : Covered [(q 4 + 8#64, j), (H.i + 24#64, 24), (H.i + 56#64, 8), (H.v, 32)]
      (holdRanges H.i H.v f) := fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨w, .tail _ (.tail _ (.tail _ inside)), first.trans part⟩
    · exact ⟨_, .head _, .refl⟩
    · exact ⟨_, .tail _ (.head _), .refl⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), .refl⟩
  have inner : Covered (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ H.kept) :=
    fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩
  obtain ⟨one, two, three, -⟩ := h.fixed (rs := f) fun r mem => ⟨r, mem, .refl⟩
  refine leads_renew h.now (h.pool.sub fun _ => BestStore.moving_sub)
    (h.pool.sub fun _ => BestStore.status_sub) h.toHoldState.moving_away call .refl
    h.regs.top sub (fun r mem => (sub r mem).imp fun u one => one.imp_left
      (List.mem_append_left _)) inner cheap
    fun q' g' heap top same' forward _ now _ spares ⟨renew, others, same, result⟩ frozen => ?_
  have quiet : ∀ r ∈ H.kept, Same r m heap := fun r mem x hit =>
    spares r (List.mem_append_right _ mem) x hit (outside_iff.mpr fun u at_ other => by
      obtain ⟨w, one, part⟩ := sub u at_
      exact h.clear r mem w one x hit (part x other))
  rw [h.regs.top]
  refine next q' g' heap result (h.regs.back top same' forward) (fun p cap hs cs t' l' ⟨lock, free,
    new, apart, apart₂, marks, view,
    own⟩ some => ?_) (fun r mem x hit off => ?_) frozen
  · obtain ⟨own', far', new⟩ := renew _ new
    refine ⟨now, ?_, ?_, h.site, h.off, h.apart, h.clear, same_all h.quiet quiet, rfl, rfl, ?_⟩
    · refine (own'.join others).sub fun r mem => List.mem_append.mpr ?_
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (.head _)
      · exact (List.mem_append.mp mem).elim .inr fun mem => .inl (.tail _ mem)
    · intro r mem
      have trace {r : Word × Nat} (mem : r ∈ (p, 8 * cap) :: (hs ++ cs)) :
          Fresh G.base H.entry.mem heap H.old r := (new r mem).trace fun o one =>
            h.fresh o (BestStore.moving_sub one)
      rcases List.mem_cons.mp mem with rfl | mem
      · exact trace (.head _)
      · rcases List.mem_append.mp mem with mem | mem
        · exact (h.fresh r (BestStore.status_sub mem)).last (others.held r mem)
        · exact trace (.tail _ mem)
    · exact h.index.build rfl lock free marks rfl view some own same apart apart₂ far' fun r mem =>
        (new r mem).off now.first fun o one =>
          h.index.off o (BestStore.moving_sub one)
  · refine spares r (List.mem_append_left _ (mem_ranges.mpr (.inr mem))) x hit
      (outside_iff.mpr fun u at_ other => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
    rcases at_ with rfl | rfl | rfl | rfl
    · exact outside_iff.mp off _ (.head _) (first x other)
    · exact one r mem x other hit
    · exact two r mem x other hit
    · exact three r mem x other hit

/-- `disconnectBlock` removes the last block from the best chain. The block `P` comes before
it. -/
theorem HoldCall.remove {p : Word} {a : List BlockHeader} {vs : List BtcLean.Block}
    (run : HoldCall G V C S H f n s t l W c depth e q m) (coins : CoinLibrary G V C H.b)
    (undo : UndoLibrary G V C H.b g) (code : Linked G.p C.code m) (site : StoreSite G S H.b g)
    (deep : C.deep ≤ depth) (args : Covered [holdArgs H.sp] f)
    (spill : Owned (reads G.p) (writes G.p) 8 (q 4 + 8#64, 32)) (a₀ : q 0 = H.b)
    (a₁ : q 3 = t) (a₃ : q 7 = p)
    (chain : c.chain = B :: vs) (settled : c.ahead = none) (view : c.view = some (p, vs))
    (tip : l = B.header :: P.header :: a) (tip' : P.header :: a = (C.after vs).headers)
    (block : c.blocks (q 1) B (vs.length + 1)) (stored : c.stored P.header.hash = some P)
    (passes : BlockPasses C.pow C.params (C.after vs) B) (fits : c.count + (B.size + P.size) ≤ T)
    (cheap : C.cost T ≤ e)
    (next : ∀ s' k q' g' heap, (q' 0 = 0#64 ∧ s'.status = s.status ∧ s'.dirty = ∅ ∧
        k ≤ c.count + (B.size + P.size)) →
      HoldRun G V C S H f n s' (S.data t) (P.header :: a) W { c with
        chain := vs
        inputs := none
        spent := fun w B' => c.spent w B' ∧ B' ∈ vs
        count := k } depth (e - C.cost T) q' heap →
      Spares f [holdArgs H.sp] m heap → Frozen (user G.p) m heap →
      Leads G.p G.lib ⟨readLE m H.sp 8, q', g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7a53c0#64, q, o, m, fs⟩ post := by
  subst a₁ a₃ tip
  have le := (coins.mono fits).trans cheap
  refine run.move args (by decide) ((undo.remove S q o m fs H.i H.v s.array _ s.room a
    s.status s.marks s.coins s.dirty c B P vs (run.start_move args (by decide) deep le)
    run.toHoldState.moving_away (fun r mem => run.index.off r (BestStore.status_sub mem))
    (fun r mem => run.pool.able r (BestStore.moving_sub mem))
    (fun r mem => run.index.apart r (List.mem_append_right _ mem)) run.index.apart₂ spill a₀
    run.site site run.index.lock rfl run.index.marks run.index.dirty run.index.free run.index.view
    run.index.array tip' run.coins chain settled view block stored passes code)) le
    fun q' g' heap ⟨nil, lock, free, p', cap, hs, cs, k, fits', new, apart, apart₂, marks, view',
      own, held⟩ regs state spares frozen => ?_
  refine next ⟨p', cap, s.status, ∅, hs, cs⟩ k q' g' heap ⟨nil, rfl, rfl, fits'⟩ ⟨⟨(state p' cap hs
    cs _ _ ⟨lock, free, new, apart, apart₂, marks, view', own⟩ (List.cons_ne_nil _ _)).less
      (.refl _) (fun r mem => ⟨r, mem, .refl⟩) ?_, held⟩, run.high, regs⟩ spares frozen
  exact Nat.sub_le_sub_left (coins.mono fits) _

/-- `connectBlock` appends a block to the best chain. The node of the block is at `x`. -/
theorem HoldCall.connect {x : Word} (run : HoldCall G V C S H f n s t l W c depth e q m)
    (coins : CoinLibrary G V C H.b) (code : Linked G.p C.code m) (deep : C.deep ≤ depth)
    (args : Covered [holdArgs H.sp] f) (spill : Owned (reads G.p) (writes G.p) 8 (q 4 + 8#64, 48))
    (a₀ : q 0 = H.b) (a₁ : q 3 = x) (tip : l = (C.after c.chain).headers)
    (node : ChainAt G.base S x (B.header :: l)) (ahead : c.ahead = some B)
    (block : c.blocks (q 1) B (c.chain.length + 1)) (spent : c.spent (q 7, q 6) B)
    (passes : BlockPasses C.pow C.params (C.after c.chain) B) (exist : C.exist (C.after c.chain) B)
    (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : ∀ s' k q' g' heap, (q' 0 = 0#64 ∧ s'.status = s.status ∧ s'.dirty = ∅ ∧
        k ≤ c.count + B.size) →
      HoldRun G V C S H f n s' x (B.header :: l) W { c with
        chain := B :: c.chain
        ahead := none
        view := none
        inputs := none
        count := k } depth (e - C.cost T) q' heap →
      Spares f [holdArgs H.sp] m heap → Frozen (user G.p) m heap →
      Leads G.p G.lib ⟨readLE m H.sp 8, q', g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7a4b20#64, q, o, m, fs⟩ post := by
  subst a₁
  have le := (coins.mono fits).trans cheap
  refine run.move args (by decide)
    ((coins.connect S q o m fs H.i H.v s.array t _ s.room l
    s.status s.marks s.coins s.dirty c B (run.start_move args (by decide) deep le)
    run.toHoldState.moving_away (fun r mem => run.index.off r (BestStore.status_sub mem))
    (fun r mem => run.pool.able r (BestStore.moving_sub mem))
    (fun r mem => run.index.apart r (List.mem_append_right _ mem)) run.index.apart₂ spill a₀
    run.site run.index.lock rfl run.index.marks run.index.dirty run.index.free run.index.view
    run.index.array tip node run.coins ahead block spent passes exist code)) le
    fun q' g' heap ⟨nil, lock, free, p, cap, hs, cs, k, fits', new, apart, apart₂, marks, view, own,
      held⟩ regs state spares frozen => ?_
  refine next ⟨p, cap, s.status, ∅, hs, cs⟩ k q' g' heap ⟨nil, rfl, rfl, fits'⟩
    ⟨⟨(state p cap hs cs _
    _ ⟨lock, free, new, apart, apart₂, marks, view, own⟩ (List.cons_ne_nil _ _)).less (.refl _)
      (fun r mem => ⟨r, mem, .refl⟩) ?_, held⟩, run.high, regs⟩ spares frozen
  exact Nat.sub_le_sub_left (coins.mono fits) _

end BtcLean.Impl.ISA.X86.Chain
