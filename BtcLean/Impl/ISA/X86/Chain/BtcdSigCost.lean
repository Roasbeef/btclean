import BtcLean.Impl.ISA.X86.Chain.BtcdCostRest

/-!
  # btcd's GetSigOpCost on x86-64

  Checked claims:
  * `leads_sigCost`: `GetSigOpCost` returns `CoinTable.costOf?`, which is the signature operation
    cost of the transaction if the view has its coins.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able BlockCoins CoinMapView Fresh Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {hs : List (Word × Nat)} {n i : Nat} {p : Word} {bs : List Word} {txs : List Tx} {tx : Tx}
  {t : CoinTable} {flags : BtcLean.Script.Flags} {g₀ : Flags} {fs : Word}
  
/-- A flag that is stored in one byte. -/
theorem widened_flag_byte (b : Prop) [Decidable b] :
    BitVec.setWidth 64 (BitVec.setWidth 8 (if b then 1#64 else 0#64)) =
      if b then 1#64 else 0#64 := by
  split <;> rfl

/-- The byte of a flag. -/
theorem stored_flag (b : Prop) [Decidable b] :
    BitVec.setWidth 64 (BitVec.setWidth 8 ((if b then 1#64 else 0#64) >>> 0)) =
      if b then 1#64 else 0#64 := by
  split <;> rfl

set_option maxRecDepth 65536 in
/-- The btcutil.Tx is at RAX, BL says whether it is a coinbase, and the view is at RCX. The two
flags are in DIL and SIL. -/
theorem leads_sigCost (lib : CoinRuntime G V) (gl : CoinInputs G S) (code : ConnectCode G m)
    (ready : Ready G S r m [(r 4 + 8#64, 32)] ([(r 1, 8)] ++ hs) (G.deep + 920) (sigCost G tx))
    (able : ∀ s ∈ hs, Able G.base S s) (apart : ∀ s ∈ hs, Away s [(r 4, 8), (r 1, 8)])
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32))
    (view : Shown (reads G.p) 8 (r 1, 8)) (map : readLE m (r 1) 8 = p)
    (coins : BlockCoins G.base S V m p bs txs hs t n) (one : bs[i]? = some (r 0))
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31) (short : ShortSpends t tx)
    (first : (r 3).setWidth 8 = if tx.Coinbase then 1#8 else 0#8)
    (hash : (r 7).setWidth 8 = if flags.p2sh then 1#8 else 0#8)
    (segwit : (r 6).setWidth 8 = if flags.witness then 1#8 else 0#8) :
    Leads G.p G.lib ⟨btcdAMD64ConnectSigCostBase, r, g₀, m, fs⟩
      (Returned G ⟨btcdAMD64ConnectSigCostBase, r, g₀, m, fs⟩ ([(r 4 + 8#64, 32)] ++ hs)
        (sigCost G tx) (CostResult G S V m p bs txs hs t n (t.costOf? flags tx))) := by
  have pool := ready.pool able apart (n := 248) (by omega) rfl
  have ready' := ready.known
  have box := coins.box one two
  have msg := box.msg
  have head : Shown (reads G.p) 8 _ := box.shown
  have head' := box.own
  clear ready able apart
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ := code
  xgo_start 240
  replace now := now.widen (hs := hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  xgo_keep pool leads_countTx (tx := tx) lib.rt lib.tokens gl.table with q₁ m₁ count
  · exact Nat.le_add_right _ _
  · have := script_size_le tx
    exact ⟨fun x mem => by have := this.1 x mem; omega, fun x mem => by have := this.2 x mem; omega⟩
  · exact Nat.le_add_right _ _
  rw [show sigCost G tx - countCost G tx = scriptHashCost G tx + scriptHashCost G tx from
    Nat.add_sub_cancel_left _ _] at now
  replace coins := coins.same lib.maps bytes
  xgo_run
  simp only [shift_four]
  have rest : ∀ (q : Nat → Word) (g : Flags) (heap : Memory) (new hs' : List (Word × Nat))
      (k : Nat), scriptHashCost G tx ≤ k →
      CostState G S V ⟨r 4, (r 4 + 8#64, 32) :: hs, sigCost G tx, m⟩ (r 4) (r 1) 32
        (G.deep + 672) new k p bs txs hs' t n heap → CostKept r p heap →
      Midway G 240 r m q heap → q 0 = BitVec.ofNat 64 (t.scriptCost flags tx) →
      (¬flags.p2sh ∨ tx.Coinbase ∨ t.HasCoins (slots tx)) →
      readLE heap (r 4 + 16#64) 1 = (if tx.Coinbase then 1#64 else 0#64) →
      readLE heap (r 4 + 33#64) 1 = (if flags.witness then 1#64 else 0#64) →
      (∀ s ∈ hs', Fresh G.base m heap hs s) → Leads G.p G.lib ⟨0x7ce2f4#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64ConnectSigCostBase, r, g₀, m, fs⟩ ((r 4 + 8#64, 32) :: hs)
          (sigCost G tx) (CostResult G S V m p bs txs hs t n (t.costOf? flags tx))) := by
    intro q g heap new hs' k cheap state kept mid at0 ok one' two' old
    rw [CoinTable.costOf?, ite_eq_right fun no => ok.elim (fun off => off no.1) no.2]
    exact leads_costRest lib gl box one two small many short (by omega) cheap ready' (by omega) args
      view state kept mid at0 one' two' old
  by_cases on : flags.p2sh = true
  · rw [ite_eq_right (by rw [hash, ite_eq_left on]; decide)]
    xgo_run
    refine leads_renew now pool .nil (fun _ _ => away_nil) (leads_hashCount (hs := hs) (n := n)
      (t := t) (p := p) (bs := bs) (txs := txs) (i := i) (tx := tx) lib gl
      ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ ?ready pool.able
      ?_ ?_ ?_ ?_ ?coins ?_ two small many ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?after
    case coins => exact coins.same lib.maps (pool.same
      (w := [(r 4 + 18446744073709551368#64, 248)]) (by region) (by region))
    case after =>
      xgo_next q₂ m₂ ⟨renew, -, -, verdict, count₂, hs', coins, fresh⟩
      obtain ⟨pool, -, old⟩ := renew hs' fresh
      by_cases ok : tx.Coinbase ∨ t.HasCoins (slots tx)
      · replace verdict := verdict.1 ok
        replace count₂ := count₂ ok
        xgo_run 148
        refine rest _ _ m₂ [] hs' _ ?_ ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩,
          connect⟩, now, pool, coins⟩ ⟨?_, ?_, ?_⟩ (by xgo_midway) ?_ (.inr ok) ?_ ?_ old
        · omega
        case refine_5 =>
          simp only [↓readPut]
          rw [← BitVec.ofNat_add, shift_four, CoinTable.scriptCost, ite_eq_left on, Nat.add_comm]
        all_goals simp only [readMemory]
        all_goals
          simp only [first, segwit]
          split <;> rfl
      · replace verdict := verdict.2 ok
        xgo_run
        xgo_return
        rw [CoinTable.costOf?, ite_eq_left ⟨on, ok⟩]
        exact ⟨⟨rfl, rfl⟩, hs', coins, old⟩
    case ready =>
      refine ready_pool now pool ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (qs := [(r 1, 8)]) ?_ ?_ ?_ ?_ ?_
        <;> try xgo_side
    all_goals simp (config := { failIfUnchanged := false }) only [↓readPut]
    case refine_1 =>
      exact (pool.less (qs := [(r 4 + 18446744073709551368#64, 8), (r 1, 8)]) (by region)).away
    case refine_4 => simp only [readMemory]
    case refine_6 => simp only [first]; split <;> rfl
    all_goals first | exact one | xgo_side
  · rw [ite_eq_left (by rw [hash, ite_eq_right on])]
    refine rest _ _ m₁ [] hs _ (Nat.le_add_right _ _)
      ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩
      ⟨?_, ?_, ?_⟩ (by xgo_midway) ?_ (.inl on) ?_ ?_ (pool.fresh m)
    case refine_4 => simp only [↓readPut, CoinTable.scriptCost, ite_eq_right on, Nat.add_zero]
    all_goals simp only [readMemory]
    all_goals
      simp only [first, segwit]
      split <;> rfl

end BtcLean.Impl.ISA.X86.Chain
