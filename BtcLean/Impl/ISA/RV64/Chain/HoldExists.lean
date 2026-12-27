import BtcLean.Impl.ISA.BlockImages.BtcdBlockRV64
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleRV64
import BtcLean.Impl.ISA.BlockImages.BtcdProcessRV64
import BtcLean.Impl.ISA.RV64.Chain.HoldFrame
import BtcLean.Impl.ISA.RV64.Chain.HoldHave
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.HoldUndo
import BtcLean.Impl.ISA.RV64.Chain.StoreAnswers

/-!
  # btcd's blockExists in a function that owns the best chain

  The function first asks the block index. If the index does not say that the database has the
  block, then it asks the database.

  Checked claims:
  * `HoldRun.ask`: the call of the database.
  * `HoldRun.exists`: `blockExists` says whether the database has a block with the given hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n ms b : List (Word × Nat)} {s : BestStore} {t p y w : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth d e k T : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {g : List (BitVec 8) → Word} {K : Hash256}

/-- The database does not have the block with the hash in the closure at X11. -/
theorem HoldRun.ask (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (store : StoreAnswers G C H.b w)
    (code : Linked G.p C.code m) (site : StoreSite G S H.b w) (deep : C.deep ≤ depth)
    (sub : Covered [(q 2 + 8#64, 16), (y, 1)] f) (use : Covered [(q 11, 24)] f)
    (separate : Separate [(q 2 + 8#64, 16), (y, 1)] [(q 11, 24)])
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 16))
    (cell : Owned G.p.readable G.p.writable 1 (y, 1)) (object : Shown G.p.readable 8 (q 11, 24))
    (arg : q 10 = readLE S.start (H.b + 40#64) 8) (one : readLE m (q 11) 8 = 0x2e9cf8#64)
    (two : readLE m (q 11 + 8#64) 8 = y) (three : readLE m (q 11 + 16#64) 8 = p)
    (zero : readLE m y 1 = 0#64) (text : Text G S p K.bytes) (none : c.stored K = none)
    (link : (q 1).toNat % 2 = 0) (fits : c.count ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 2 + 8#64, 16), (y, 1)] s t l W c.count depth
      (e - C.cost T) m (q 1) (fun q heap => q 10 = 0#64 ∧ readLE heap y 1 = 0#64) (fun _ _ => c)
      post) : Leads G.p G.lib ⟨w, q, m⟩ post :=
  run.grown lib coins (store S q m y p s.coins c K (run.ready link sub use deep
    ((coins.mono fits).trans cheap) separate) run.able spill cell site arg object one two three
    zero text run.coins none code) sub fits cheap next

set_option maxRecDepth 65536 in
/-- `blockExists` gets the BlockChain and a hash. The caller owns the two words for the arguments
and the ranges `b`. -/
theorem leads_blockExists (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (look : IndexLook G V) (store : StoreAnswers G C H.b w) (site : StoreSite G S H.b w)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (index : Linked G.p BtcdIndexRV64.image m)
    (code : Linked G.p BtcdBlockRV64.image m) (coinCode : Linked G.p C.code m)
    (bool : Constant S btcdRV64BoolTypeBase btcdRV64BoolType)
    (type : Constant S btcdRV64QueryClosureTypeBase btcdRV64QueryClosureType)
    (run : HoldRun G V C S H f n s t l W c depth e q m)
    (split : d + 40 ≤ depth) (deep : G.deep + 512 ≤ d) (deep' : C.deep ≤ d)
    (use : Covered [(H.sp + 8#64, 16)] f) (leave : Covered b f)
    (far : ∀ r ∈ b, Away r [(H.sp + 8#64, 16)])
    (cover : ∀ r ∈ f, ∀ x, Hits r x → ∃ u ∈ [(H.sp + 8#64, 16)] ++ b, Hits u x)
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 8#64, 16))
    (own : Within S.I (H.i + 48#64, 8)) (nodes : V.nodes H.base (S.data (H.i + 48#64)) ms g k)
    (kept : ∀ r ∈ ms, r ∈ H.kept) (off : ∀ r ∈ ms, Off G r)
    (known : g (hashKey K) ≠ 0#64 → (g (hashKey K) + 112#64, 1) ∈ s.status)
    (data : haveWord W (g (hashKey K)) = flagWord (c.stored K).isSome) (a₀ : q 10 = H.b)
    (text : Text G S (q 11) K.bytes) (even : (q 1).toNat % 2 = 0) (fits : c.count ≤ T)
    (cheap : 2 * G.fee + C.cost T ≤ e) :
    Leads G.p G.lib ⟨btcdRV64BlockExistsBase, q, m⟩ fun o => o.pc = q 1 ∧
      (∀ r ∈ b, Same r m o.mem) ∧ o.regs 10 = flagWord (c.stored K).isSome ∧ o.regs 11 = 0#64 ∧
      ∃ cs j, j ≤ c.count ∧ HoldRun G V C S H f n { s with coins := cs } t l W
        { c with count := j } depth (e - (2 * G.fee + C.cost T)) o.regs o.mem := by
  obtain ⟨sp, at_⟩ : ∃ sp, H.sp = sp + 40#64 := ⟨H.sp - 40#64, by bv_omega⟩
  have here : H.sp + 8#64 = sp + 48#64 := by rw [at_]; bv_omega
  rw [here] at use far cover spill
  have sub : sp = H.sp - BitVec.ofNat 64 40 := by rw [at_]; bv_omega
  have top' : q 2 = sp + 40#64 := run.top.trans at_
  have bound := Stack.bound_below run.now.stack (n := 0) (e := 0) rfl (by omega)
  rw [at_] at bound
  have guard := run.now.world.guard
  have guard_in := run.now.world.guard_in
  have thread := run.thread
  have frame := Stack.owned run.now.stack (n := 40) (by omega) (by decide)
  rw [← sub] at frame
  have was := run
  replace nodes : V.nodes m (S.data (H.i + 48#64)) ms g k :=
    lib.nodes_same nodes fun r mem => run.quiet r (kept r mem)
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := run.site
  obtain ⟨shown₁, own₁, shown₂, own₂, method, even'⟩ := id site
  have flag := rt.flag
  replace run := run.enter (d := d) (a := [(sp + 48#64, 16)])
    (q' := Btcd.RiscV.put q 2 sp) sub split (by decide) use (List.pairwise_singleton _ _)
      leave far rfl thread
  simp only [BitVec.add_assoc, addLiterals] at bound
  hold_facts
  clear top
  go_run
  rw [ite_eq_left bound]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).stored (K := K) lib coins look jumps index ?_ ?_
    (by omega) own nodes (fun r mem => List.mem_append_right _ (kept r mem)) off ?_ ?_ known ?_
    with [q₁, heap] answer
  rw [data] at answer
  cases stored : (c.stored K).isSome with
  | true =>
    replace answer : q₁ 10 = 1#64 := by rw [answer, stored]; rfl
    go_run
    rw [even_target _ even]
    exact .done ⟨rfl, fun r mem => run.quiet r (List.mem_append_left _ mem),
      by simp only [readPut]; rfl, by simp only [readPut], s.coins, c.count, le_rfl,
      HoldRun.less (f := f) (was.leave (g := []) run (fun r mem => .tail _ mem) cover
        (List.nil_sublist _) (fun _ mem => nomatch mem) (fun _ mem => nomatch mem) at_.symm
          run.thread) (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (by omega)⟩
  | false =>
    replace answer : q₁ 10 = 0#64 := by rw [answer, stored]; rfl
    have size₁ : readLE S.start 0x4a1dc0#64 8 = 1#64 := bool.read 0 8 1 (by decide)
    have size₂ : readLE S.start 0x519140#64 8 = 24#64 := type.read 0 8 24 (by decide)
    have own₁ : Within S.I (0x4a1dc0#64, 48) := bool.own
    have own₂ : Within S.I (0x519140#64, 48) := type.own
    go_run
    hold_call (run.scratch lib coins ?_ ?_ ?_).objectNear rt lib coins ?_ deep 1 1 ?_ ?_ (by decide)
      rfl rfl ?_ ?_ with [q₂, heap] ⟨cell, zero⟩
    go_run
    hold_call (run.scratch lib coins ?_ ?_ ?_).objectNear rt lib coins ?_ deep 24 8 ?_ ?_
      (by decide) rfl rfl ?_ ?_ with [q₃, heap] ⟨object, zeros⟩
    go_run
    hold_meet 0x2e9cae [5 ↦ q₂ 10, 6 ↦ q 11, 10] with q₄ heap
    go_run
    rw [even_target _ even']
    hold_call (run.scratch lib coins ?_ ?_ ?_).ask (y := q₂ 10) (p := q 11) (K := K) (T := T) lib
      coins store coinCode site deep' ?_ ?_ ?_ ?_ cell ?_ ?_ ?_ ?_ ?_ ?_ text ?_ ?_ fits
      ?_ with [cs, j, q₅, heap] ⟨few, nil, no⟩
    · simpa using stored
    go_run
    rw [even_target _ even]
    exact .done ⟨rfl, fun r mem => run.quiet r (List.mem_append_left _ mem),
      by simp only [readPut]; rfl, by simp only [readPut], cs, j, few,
      HoldRun.less (f := f) (was.leave (g := []) run
        (fun r mem => .tail _ (.tail _ (.tail _ mem))) cover (List.nil_sublist _)
          (fun _ mem => nomatch mem) (fun _ mem => nomatch mem) at_.symm run.thread) (.refl _)
            (fun r mem => ⟨r, .tail _ (.tail _ mem), .refl⟩) (by omega)⟩

/-- A call of `blockExists`. It may change the storage of the coins. -/
theorem HoldRun.exists (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (look : IndexLook G V) (store : StoreAnswers G C H.b w) (site : StoreSite G S H.b w)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (index : Linked G.p BtcdIndexRV64.image m)
    (code : Linked G.p BtcdBlockRV64.image m) (coinCode : Linked G.p C.code m)
    (bool : Constant S btcdRV64BoolTypeBase btcdRV64BoolType)
    (type : Constant S btcdRV64QueryClosureTypeBase btcdRV64QueryClosureType)
    (run : HoldRun G V C S H f n s t l W c depth e q m)
    (split : d + 40 ≤ depth) (deep : G.deep + 512 ≤ d) (deep' : C.deep ≤ d)
    (use : Covered [(H.sp + 8#64, 16)] f) (leave : Covered b f)
    (far : ∀ r ∈ b, Away r [(H.sp + 8#64, 16)])
    (cover : ∀ r ∈ f, ∀ x, Hits r x → ∃ u ∈ [(H.sp + 8#64, 16)] ++ b, Hits u x)
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 8#64, 16))
    (own : Within S.I (H.i + 48#64, 8)) (nodes : V.nodes H.base (S.data (H.i + 48#64)) ms g k)
    (kept : ∀ r ∈ ms, r ∈ H.kept) (off : ∀ r ∈ ms, Off G r)
    (known : g (hashKey K) ≠ 0#64 → (g (hashKey K) + 112#64, 1) ∈ s.status)
    (data : haveWord W (g (hashKey K)) = flagWord (c.stored K).isSome) (a₀ : q 10 = H.b)
    (text : Text G S (q 11) K.bytes) (even : (q 1).toNat % 2 = 0) (fits : c.count ≤ T)
    (cheap : 2 * G.fee + C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(H.sp + 8#64, 16)] s t l W c.count depth
      (e - (2 * G.fee + C.cost T)) m (q 1)
      (fun q _ => q 10 = flagWord (c.stored K).isSome ∧ q 11 = 0#64) (fun _ _ => c) post) :
    Leads G.p G.lib ⟨btcdRV64BlockExistsBase, q, m⟩ post := by
  refine ((leads_blockExists rt lib coins look store site jumps index code coinCode bool type run
    split deep deep' use leave far cover spill own nodes kept off known data a₀ text even fits
      cheap).frozen G.keep).bind fun o ⟨⟨at_, same, answer, nil, cs, j, few, run⟩, frozen⟩ => ?_
  obtain ⟨_, q', heap⟩ := o
  subst at_
  refine next cs j q' heap ⟨few, answer, nil⟩ run (fun r mem x hit away => ?_) frozen
  obtain ⟨u, at_, other⟩ := cover r mem x hit
  rcases List.mem_append.mp at_ with at_ | at_
  · exact absurd other (outside_iff.mp away u at_)
  · exact same u at_ x other

end BtcLean.Impl.ISA.RV64.Chain
