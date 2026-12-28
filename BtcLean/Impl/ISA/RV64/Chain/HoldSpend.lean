import BtcLean.Impl.ISA.RV64.Chain.HoldUndo
import BtcLean.Impl.ISA.RV64.Chain.HoldView

/-!
  # Calls in a reorganization that spend coins

  Checked claims:
  * `HoldRun.give`: a new object joins the storage of the coins.
  * `HoldRun.count`: `countSpentOutputs` counts the coins that a block spends.
  * `HoldRun.store`: `connectTransactions` changes the coins of the cache.
  * `HoldRun.missing`: it misses a coin and returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e T : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {B : BtcLean.Block} {r : Word × Nat}

/-- A new object joins the storage of the coins. -/
theorem HoldRun.give (run : HoldRun G V C S H (r :: f) n s t l W c depth e q m)
    (coins : CoinLibrary G V C H.b) (new : r ∈ n) :
    HoldRun G V C S H f n { s with coins := r :: s.coins } t l W c depth e q m := by
  have run' : HoldRun G V C S (H.hosting [] m) (r :: f) n s t l W c depth e q m :=
    ⟨{ run.toHoldState with quiet := fun _ _ _ _ => rfl }, run.coins⟩
  exact run'.deposit ⟨fun _ mem => (nomatch mem), run.quiet⟩ new
    (coins.more run.coins fun _ mem => .tail _ mem)

/-- `countSpentOutputs` counts the coins that the block spends. -/
theorem HoldRun.count {j : Nat} (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (code : Linked G.p C.code m)
    (deep : C.deep ≤ depth) (sub : Covered [(q 2 + 8#64, 8)] f)
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 8)) (block : c.blocks (q 10) B j)
    (some : B.txs.val ≠ []) (link : (q 1).toNat % 2 = 0) (fits : c.count + B.size ≤ T)
    (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 2 + 8#64, 8)] s t l W (c.count + B.size) depth
      (e - C.cost T) m (q 1) (fun q _ => q 10 = BitVec.ofNat 64 (spendCount B)) (fun _ _ => c)
      post) : Leads G.p G.lib ⟨0x2dfc20#64, q, m⟩ post :=
  run.grown lib coins (coins.count S q m s.coins c B j (run.ready (qs := []) link sub
    (fun _ mem => nomatch mem) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill run.coins block some code)
    sub fits cheap next

/-- `connectTransactions` changes the coins of the cache. The slice for the spent coins is
at `x`. -/
theorem HoldRun.store {x d : Word} (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (code : Linked G.p C.code m)
    (exist : C.exist (C.after c.chain) B) (deep : C.deep ≤ depth)
    (sub : Covered [(q 2 + 8#64, 24), (x, 24)] f)
    (separate : Separate [(q 2 + 8#64, 24), (x, 24)] [])
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 24))
    (cache : Within S.I (H.b + 184#64, 8)) (a₀ : q 10 = S.data (H.b + 184#64)) (a₂ : q 12 = x)
    (settled : c.ahead = none) (block : c.blocks (q 11) B (c.chain.length + 1))
    (tall : c.chain.length + 1 < 2 ^ 31)
    (passes : BlockPasses C.pow C.params (C.after c.chain) B)
    (cell : Owned G.p.readable G.p.writable 8 (x, 24)) (data : readLE m x 8 = d)
    (len : readLE m (x + 8#64) 8 = 0#64)
    (cap : readLE m (x + 16#64) 8 = BitVec.ofNat 64 (spendCount B))
    (room : (d, 40 * spendCount B) ∈ s.coins)
    (own : Owned G.p.readable G.p.writable 8 (d, 40 * spendCount B))
    (link : (q 1).toNat % 2 = 0) (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 2 + 8#64, 24), (x, 24)] s t l W (c.count + B.size) depth
      (e - C.cost T) m (q 1) (fun q _ => q 10 = 0#64) (fun _ heap => { c with
        ahead := some B
        view := none
        inputs := none
        spent := fun w B' => c.spent w B' ∨
          w = (readLE heap x 8, readLE heap (x + 8#64) 8) ∧ B' = B }) post) :
    Leads G.p G.lib ⟨0x2f5ac8#64, q, m⟩ post := by
  subst a₂ data
  exact run.grown lib coins ((coins.store S q m s.coins c B (spendCount B) (run.ready (qs := [])
    link sub (fun _ mem => nomatch mem) deep ((coins.mono fits).trans cheap) separate) run.able
    spill cache a₀ run.coins settled block tall passes cell len cap room own rfl code).mono
      fun _ h => h.imp fun _ _ out => out.1 exist) sub fits cheap next

/-- `connectTransactions` misses a coin. The function goes on without the coins. -/
theorem HoldRun.missing {x d : Word} (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (code : Linked G.p C.code m)
    (exist : ¬C.exist (C.after c.chain) B) (deep : C.deep ≤ depth)
    (sub : Covered [(q 2 + 8#64, 24), (x, 24)] f)
    (separate : Separate [(q 2 + 8#64, 24), (x, 24)] [])
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 24))
    (cache : Within S.I (H.b + 184#64, 8)) (a₀ : q 10 = S.data (H.b + 184#64)) (a₂ : q 12 = x)
    (settled : c.ahead = none) (block : c.blocks (q 11) B (c.chain.length + 1))
    (tall : c.chain.length + 1 < 2 ^ 31)
    (passes : BlockPasses C.pow C.params (C.after c.chain) B)
    (cell : Owned G.p.readable G.p.writable 8 (x, 24)) (data : readLE m x 8 = d)
    (len : readLE m (x + 8#64) 8 = 0#64)
    (cap : readLE m (x + 16#64) 8 = BitVec.ofNat 64 (spendCount B))
    (room : (d, 40 * spendCount B) ∈ s.coins)
    (own : Owned G.p.readable G.p.writable 8 (d, 40 * spendCount B))
    (link : (q 1).toNat % 2 = 0) (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : ∀ q' heap, q' 10 ≠ 0#64 ∧ q' 10 ≠ ruleErrorTable →
      HoldState G V S H f n { s with coins := [] } t l W depth (e - C.cost T) q' heap →
      Spares f [(q 2 + 8#64, 24), (x, 24)] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨0x2f5ac8#64, q, m⟩ post := by
  subst a₂ data
  have le := (coins.mono fits).trans cheap
  exact run.toHoldState.turn lib (coins.store S q m s.coins c B (spendCount B) (run.ready
    (qs := []) link sub (fun _ mem => nomatch mem) deep le separate) run.able spill cache a₀
    run.coins settled block tall passes cell len cap room own rfl code) sub le
    fun q' heap out state spares frozen => next q' heap (out.2 exist)
      ((state [] fun _ mem => nomatch mem).less (.refl _) (fun r mem => ⟨r, mem, .refl⟩)
        (Nat.sub_le_sub_left (coins.mono fits) _)) spares frozen

end BtcLean.Impl.ISA.RV64.Chain
