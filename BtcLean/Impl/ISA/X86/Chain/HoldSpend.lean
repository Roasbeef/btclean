import BtcLean.Impl.ISA.RV64.Chain.HoldState
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall
import BtcLean.Impl.ISA.X86.Chain.HoldUndo
import BtcLean.Impl.ISA.X86.Chain.HoldView

/-!
  # Calls in a reorganization that spend coins on x86-64

  Checked claims:
  * `HoldRun.give`: a new object joins the storage of the coins.
  * `HoldCall.count`: `countSpentOutputs` counts the coins that a block spends.
  * `HoldCall.store`: `connectTransactions` changes the coins of the cache.
  * `HoldCall.lose`: a call changes the objects for the coins. The function goes on without them.
  * `HoldCall.missing`: it misses a coin and returns an error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Fresh Given IndexView Separate same_all)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n rs : List (Word × Nat)} {s : BestStore} {t pc fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k T : Nat} {q : Nat → Word} {o : Flags}
  {m : Memory}
  {out : (Nat → Word) → Memory → Prop} {post : State → Prop} {B : BtcLean.Block} {r : Word × Nat}

/-- A new object joins the storage of the coins. -/
theorem HoldRun.give (run : HoldRun G V C S H (r :: f) n s t l W c depth e q m)
    (coins : CoinLibrary G V C H.b) (new : r ∈ n) :
    HoldRun G V C S H f n { s with coins := r :: s.coins } t l W c depth e q m := by
  have run' : HoldRun G V C S (H.hosting [] m) (r :: f) n s t l W c depth e q m :=
    ⟨⟨{ run.toHoldState with quiet := fun _ _ _ _ => rfl }, run.coins⟩, run.high, run.regs⟩
  exact run'.deposit ⟨fun _ mem => (nomatch mem), run.quiet⟩ new
    (coins.more run.coins fun _ mem => .tail _ mem)

/-- `countSpentOutputs` counts the coins that the block spends. -/
theorem HoldCall.count {j : Nat} (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (code : Linked G.p C.code m)
    (deep : C.deep ≤ depth) (sub : Covered [(q 4 + 8#64, 8)] f)
    (spill : Owned (reads G.p) (writes G.p) 8 (q 4 + 8#64, 8)) (block : c.blocks (q 0) B j)
    (some : B.txs.val ≠ []) (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 4 + 8#64, 8)] s t l W (c.count + B.size) depth
      (e - C.cost T) m fs (fun q _ => q 0 = BitVec.ofNat 64 (spendCount B)) (fun _ _ => c)
      post) : Leads G.p G.lib ⟨0x7a5c80#64, q, o, m, fs⟩ post :=
  run.grown lib coins (coins.count S q o m fs s.coins c B j (run.ready (qs := []) sub
    (fun _ mem => nomatch mem) (by rw [run.regs.top]; region) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill run.coins block some code)
    sub fits cheap next

/-- `connectTransactions` changes the coins of the cache. The slice for the spent coins is
at `x`. -/
theorem HoldCall.store {x d : Word} (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (code : Linked G.p C.code m)
    (exist : C.exist (C.after c.chain) B) (deep : C.deep ≤ depth)
    (sub : Covered [(q 4 + 8#64, 24), (x, 24)] f)
    (free : Away (H.sp, 8) [(q 4 + 8#64, 24), (x, 24)])
    (separate : Separate [(q 4 + 8#64, 24), (x, 24)] [])
    (spill : Owned (reads G.p) (writes G.p) 8 (q 4 + 8#64, 24))
    (cache : Within S.I (H.b + 184#64, 8)) (a₀ : q 0 = S.data (H.b + 184#64)) (a₂ : q 1 = x)
    (settled : c.ahead = none) (block : c.blocks (q 3) B (c.chain.length + 1))
    (passes : BlockPasses C.pow C.params (C.after c.chain) B)
    (cell : Owned (reads G.p) (writes G.p) 8 (x, 24)) (data : readLE m x 8 = d)
    (len : readLE m (x + 8#64) 8 = 0#64)
    (cap : readLE m (x + 16#64) 8 = BitVec.ofNat 64 (spendCount B))
    (room : (d, 40 * spendCount B) ∈ s.coins)
    (own : Owned (reads G.p) (writes G.p) 8 (d, 40 * spendCount B))
    (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 4 + 8#64, 24), (x, 24)] s t l W (c.count + B.size) depth
      (e - C.cost T) m fs (fun q _ => q 0 = 0#64) (fun _ heap => { c with
        ahead := some B
        view := none
        inputs := none
        spent := fun w B' => c.spent w B' ∨
          w = (readLE heap x 8, readLE heap (x + 8#64) 8) ∧ B' = B }) post) :
    Leads G.p G.lib ⟨0x7bdf60#64, q, o, m, fs⟩ post := by
  subst a₂ data
  exact run.grown lib coins
    ((coins.store S q o m fs s.coins c B (spendCount B) (run.ready (qs := [])
      sub (fun _ mem => nomatch mem) free deep ((coins.mono fits).trans cheap) separate) run.able
      spill cache a₀ run.coins settled block passes cell len cap room own rfl code).mono
      fun _ h => h.imp fun _ _ out => out.1 exist) sub fits cheap next

/-- A call changes the objects for the coins and some ranges of the function. Nothing is known
about the coins. -/
theorem HoldCall.lose (h : HoldCall G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (call : Leads G.p G.lib ⟨pc, q, o, m, fs⟩
      (Returned G ⟨pc, q, o, m, fs⟩ (rs ++ s.coins) k out))
    (sub : Covered rs f) (cheap : k ≤ e)
    (next : ∀ q' g' heap, out q' heap → HoldRegs G (H.sp + 8#64) q' →
      (∀ cs, (∀ r ∈ cs, Fresh G.base m heap s.coins r) →
        HoldState G.base V S H f n { s with coins := cs } t l W depth (e - k)
          (holdRegs H.sp G.thread) heap) →
      Spares f rs m heap → Frozen (user G.p) m heap →
      Leads G.p G.lib ⟨readLE m H.sp 8, q', g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, q, o, m, fs⟩ post := by
  obtain ⟨one, two, three, far⟩ := h.fixed sub
  have inner : Covered (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ H.kept) :=
    fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩
  have own : Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩
  refine leads_renew h.now (h.pool.sub fun _ => BestStore.coins_sub)
    (h.pool.sub fun _ => BestStore.others_sub) h.index.far call .refl h.regs.top own
    (fun r mem => (own r mem).imp fun u one => one.imp_left (List.mem_append_left _)) inner cheap
    fun q' g' heap top same' forward _ now _ spares ⟨renew, others, bytes, result⟩ frozen => ?_
  rw [h.regs.top]
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept) (away : Away r rs) :
      Same r m heap := fun x hit => spares r mem x hit
    (outside_iff.mpr fun u one other => away u one x hit other)
  have quiet : ∀ r ∈ H.kept, Same r m heap := fun r mem =>
    same (List.mem_append_right _ mem) (far r mem)
  refine next q' g' heap result (h.regs.back top same' forward) (fun cs new => ?_)
    (fun r mem => spares r (.tail _ (.tail _ (.tail _ (List.mem_append_left _ mem))))) frozen
  obtain ⟨own, far, new⟩ := renew cs new
  have lock := h.index.lock
  have free := h.index.free
  have first : Same (H.i + 24#64, 24) m heap := same (.head _) one
  have third : Same (H.v, 32) m heap := same (.tail _ (.tail _ (.head _))) three
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  have others' := h.index.renew (cs := []) (fun _ mem => nomatch mem) fun _ mem => nomatch mem
  refine ⟨now, (own.join others).sub fun r mem => List.mem_append.mpr (BestStore.mem_renew.mp mem),
    fun r mem => ?_, h.site, h.off, h.apart, h.clear, same_all h.quiet quiet, rfl,
    rfl, (best_same others' lib (lock.same first) (same (.tail _ (.head _)) two)
      (fun x hit => third x (part x hit)) ((third.read (by region)).trans free)
        fun r mem => ?_).renew (cs := cs) far fun r mem => ?_⟩
  · rcases BestStore.mem_renew.mp mem with mem | mem
    · exact (new r mem).trace fun o one => h.fresh o (BestStore.coins_sub one)
    · exact (h.fresh r (BestStore.others_sub mem)).last (others.held r mem)
  · exact bytes r ((BestStore.mem_renew.mp mem).resolve_left fun mem => nomatch mem)
  · exact (new r mem).off now.first fun o one => h.index.off o (BestStore.coins_sub one)

/-- `connectTransactions` misses a coin. The function goes on without the coins. -/
theorem HoldCall.missing {x d : Word} (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (code : Linked G.p C.code m)
    (exist : ¬C.exist (C.after c.chain) B) (deep : C.deep ≤ depth)
    (sub : Covered [(q 4 + 8#64, 24), (x, 24)] f)
    (free : Away (H.sp, 8) [(q 4 + 8#64, 24), (x, 24)])
    (separate : Separate [(q 4 + 8#64, 24), (x, 24)] [])
    (spill : Owned (reads G.p) (writes G.p) 8 (q 4 + 8#64, 24))
    (cache : Within S.I (H.b + 184#64, 8)) (a₀ : q 0 = S.data (H.b + 184#64)) (a₂ : q 1 = x)
    (settled : c.ahead = none) (block : c.blocks (q 3) B (c.chain.length + 1))
    (passes : BlockPasses C.pow C.params (C.after c.chain) B)
    (cell : Owned (reads G.p) (writes G.p) 8 (x, 24)) (data : readLE m x 8 = d)
    (len : readLE m (x + 8#64) 8 = 0#64)
    (cap : readLE m (x + 16#64) 8 = BitVec.ofNat 64 (spendCount B))
    (room : (d, 40 * spendCount B) ∈ s.coins)
    (own : Owned (reads G.p) (writes G.p) 8 (d, 40 * spendCount B))
    (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : ∀ q' g heap, q' 0 ≠ 0#64 ∧ q' 0 ≠ ruleErrorTable → HoldRegs G (H.sp + 8#64) q' →
      HoldState G.base V S H f n { s with coins := [] } t l W depth (e - C.cost T)
        (holdRegs H.sp G.thread) heap →
      Spares f [(q 4 + 8#64, 24), (x, 24)] m heap → Frozen (user G.p) m heap →
      Leads G.p G.lib ⟨readLE m H.sp 8, q', g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7bdf60#64, q, o, m, fs⟩ post := by
  subst a₂ data
  have le := (coins.mono fits).trans cheap
  exact run.lose lib (coins.store S q o m fs s.coins c B (spendCount B) (run.ready
    (qs := []) sub (fun _ mem => nomatch mem) free deep le separate) run.able spill cache a₀
    run.coins settled block passes cell len cap room own rfl code) sub le
    fun q' g heap out regs state spares frozen => next q' g heap (out.2 exist) regs
      ((state [] fun _ mem => nomatch mem).less (.refl _) (fun r mem => ⟨r, mem, .refl⟩)
        (Nat.sub_le_sub_left (coins.mono fits) _)) spares frozen

end BtcLean.Impl.ISA.X86.Chain
