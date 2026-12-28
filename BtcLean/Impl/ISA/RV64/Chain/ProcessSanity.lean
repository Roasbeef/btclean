import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockSanity
import BtcLean.Impl.ISA.RV64.Chain.HoldContext
import BtcLean.Impl.ISA.RV64.Chain.ProcessStop

/-!
  # ProcessBlock calls checkBlockSanity

  Checked claims:
  * `ProcessState.sanity`: the function goes on. If the block is right, then the caches have more
    ids.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide Go BlockRules

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {hs ms os : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word}
  {c : CoinState} {depth e k : Nat} {back x fl p d a : Word} {B : BtcLean.Block} {j len cap : Nat}
  {bxs : List Word} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {P : Orphans}
  {q : Nat → Word} {m : Memory} {Z : SetView} {times : Nat → Prop} {post : State → Prop}
  {limit : Int}

set_option maxRecDepth 65536 in
/-- The function checkBlockSanity writes the caches of the transactions. -/
theorem ProcessState.sanity
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (orphans : OrphanLibrary G O H.b)
    (given : SanityLibs G S Z d times) (deep : G.deep + 1160 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 216)) (box : BlockBoxAt G S x B)
    (boxes : ∀ i < B.txs.val.length,
      bxs[i]? = some (S.data (S.data (x + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : B.size < 2 ^ 32) (max : BigAt G S (q 11) a len cap limit) (a₀ : q 10 = x)
    (a₂ : q 12 = 0x5ebc50#64) (a₃ : q 13 = d) (link : (q 1).toNat % 2 = 0)
    (cheap : sanityCost G Z B.txs.val ≤ e)
    (pass : ∀ ks hs' q' heap, q' 10 = 0#64 →
      SanityVerdict limit B.header (q 14 &&& 2#64 == 0#64) times none → BodyChecked B →
      ProcessState G V C O S { H with kept := ks, base := heap } s t W c depth
        (e - sanityCost G Z B.txs.val) back x fl p B j bxs hs' ms os f T k P q' heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post)
    (fail : ∀ ks q' heap error, q' 10 = ruleErrorTable →
      SanityVerdict limit B.header (q 14 &&& 2#64 == 0#64) times error →
      ¬(error = none ∧ BodyChecked B) →
      ProcessStop G V C O S { H with kept := ks, base := heap } s t W c depth 0 back x fl ms os f
        T k P q' heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64BlockSanityBase, q, m⟩ post := by
  obtain ⟨main, rfl, blocks, store, caches, pool, code⟩ := h
  have run := main.run
  hold_facts
  subst a₀
  have sub : Covered [(H.sp + 8#64, 40)] ((q 10 + 8#64, 64) :: processFrame H) := by region
  have kept {r : Word × Nat} (mem : r ∈ boxCells bxs ++ (hs ++ (ms ++ os))) : r ∈ H.kept :=
    (store.grants r mem).1
  have far : ∀ r ∈ boxCells bxs ++ (hs ++ (ms ++ os)), Away r s.ranges := fun r mem u at_ =>
    (run.pool.away u at_ r (List.mem_append_right _ (kept mem))).symm
  have call := leads_blockSanity given code.sanity (r := q) (m := H.base)
    (run.lend (rs := [(q 2 + 8#64, 40)]) (d := G.deep + 584 + 576) (fun r mem =>
      store.grants r ((List.mem_append.mp mem).elim (List.mem_append_left _) fun mem =>
        List.mem_append_right _ (List.mem_append_left _ mem))) link (by rw [top]; exact sub)
        (by omega) cheap ⟨fun _ mem => (nomatch mem), trivial⟩ store.pairs
        fun r mem u at_ => store.away r mem u (List.mem_append_left _ at_))
    (by rw [top]; region) box boxes max a₂ a₃ size caches
  rw [top] at call
  have call' : Leads G.p G.lib ⟨btcdRV64BlockSanityBase, q, H.base⟩ (Returned G
      ⟨btcdRV64BlockSanityBase, q, H.base⟩ ([(H.sp + 8#64, 40)] ++ ([] ++ boxCells bxs))
      (sanityCost G Z B.txs.val) fun q' heap =>
        BlockVerdict G H.base hs bxs B limit (q 14 &&& 2#64 == 0#64) times q' heap ∧
          ∀ y, G.heap.live H.base y → G.heap.live heap y) :=
    call.mono fun _ back => { back with out := ⟨back.out, back.live⟩ }
  refine run.exchange (zs := []) lib coins store.grants ⟨fun _ mem => (nomatch mem),
    fun _ mem => (nomatch mem), fun _ mem => (nomatch mem), fun _ mem => (nomatch mem)⟩
    (fun _ mem => (nomatch mem)) (fun _ mem => (nomatch mem)) (run.origin store.grants store.first)
    store.away far call' sub cheap
    fun q' heap ⟨⟨error, verdict, value, news⟩, live⟩ renew same spares frozen => ?_
  have alive : ∀ r ∈ boxCells bxs, Fresh G H.base heap ([] ++ boxCells bxs) r := fun r mem x hit =>
    have at_ := store.grants r (List.mem_append_left _ mem)
    ⟨(at_.2.1 x hit).1, (at_.2.1 x hit).2.1,
      live x (run.now.held r (List.mem_append_right _ at_.1) x hit).live, fun _ => ⟨r, mem, hit⟩⟩
  have small : Covered [(H.sp + 8#64, 40)] (processScratch H.sp) := by region
  have others : ∀ r ∈ ms ++ os, Same r H.base heap := fun r mem =>
    same r (List.mem_append_right _ mem)
  have tail {r : Word × Nat} (mem : r ∈ ms ++ os) : r ∈ hs ++ (ms ++ os) :=
    List.mem_append_right _ mem
  have pool' : O.holds S heap H.b os P := orphans.same pool fun r mem =>
    others r (List.mem_append_right _ mem)
  have nodes := lib.nodes_same blocks.nodes fun r mem => others r (List.mem_append_left _ mem)
  by_cases good : error = none ∧ BodyChecked B
  · obtain ⟨new, got⟩ := news good
    obtain ⟨run', grants, near, first⟩ := renew (boxCells bxs ++ new) fun r mem =>
      (List.mem_append.mp mem).elim (alive r) fun mem =>
        (got.fresh r mem).more (List.nil_subset _)
    have clear : ∀ r ∈ boxCells bxs, Away r new := fun r mem u at_ y hit other => by
      obtain ⟨_, no, _⟩ := (got.fresh u at_ y other).2.2.2
        (run.now.held r (List.mem_append_right _ (kept (List.mem_append_left _ mem))) y hit).live
      cases no
    obtain ⟨rfl, body⟩ := good
    exact pass _ (hs ++ new) q' heap (value.1 ⟨rfl, body⟩) verdict body ⟨main.move run' small
      spares, rfl, { blocks with index := run'.index, coins := run'.coins, nodes := nodes },
      store.grow grants first clear fun r mem u at_ => near r (List.mem_append_right _ mem) u
        (List.mem_append_left _ (tail at_)), got.caches, pool', code.frozen frozen⟩
  · obtain ⟨run', grants, near, first⟩ := renew [] fun _ mem => nomatch mem
    have back := main.move run' small spares
    exact fail _ q' heap error (value.2 good) verdict good ⟨run'.less (List.sublist_cons_self _ _)
      (fun r mem => ⟨r, mem, .refl⟩) (Nat.zero_le _), back.slots, back.taken,
      { blocks with index := run'.index, coins := run'.coins, nodes := nodes },
      fun r mem => grants r (tail mem), fun r mem => first r (tail mem), store.apart, pool',
      code.frozen frozen⟩

end BtcLean.Impl.ISA.RV64.Chain
