import BtcLean.Impl.ISA.RV64.Chain.BtcdCostRest

/-!
  # btcd's GetSigOpCost on RV64

  Checked claims:
  * `leads_sigCost`: `GetSigOpCost` returns `CoinTable.costOf?`, which is the signature operation
    cost of the transaction if the view has its coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {hs : List (Word × Nat)} {n i : Nat} {p : Word} {bs : List Word} {txs : List Tx} {tx : Tx}
  {t : CoinTable} {flags : Flags}

/-- A flag that is stored in one byte. -/
theorem flag_byte (b : Prop) [Decidable b] :
    BitVec.setWidth 64 (BitVec.setWidth 8 (if b then 1#64 else 0#64)) =
      if b then 1#64 else 0#64 := by
  split <;> rfl

/-- The byte of a flag. -/
theorem stored_flag (b : Prop) [Decidable b] :
    BitVec.setWidth 64 (BitVec.setWidth 8 ((if b then 1#64 else 0#64) >>> 0)) =
      if b then 1#64 else 0#64 := by
  split <;> rfl

set_option maxRecDepth 65536 in
/-- The btcutil.Tx is at X10, X11 says whether it is a coinbase, and the view is at X12. The two
flags are at X13 and X14. -/
theorem leads_sigCost (lib : CoinRuntime G V) (gl : CoinInputs G S) (code : ConnectCode G.p m)
    (ready : Ready G S r m [(r 2 + 8#64, 32)] ([(r 12, 8)] ++ hs) (G.deep + 872) (sigCost G tx))
    (able : ∀ s ∈ hs, Able G S s) (apart : ∀ s ∈ hs, Away s [(r 12, 8)])
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32))
    (view : Shown G.p.readable 8 (r 12, 8)) (map : readLE m (r 12) 8 = p)
    (coins : BlockCoins G S V m p bs txs hs t n) (one : bs[i]? = some (r 10))
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31) (short : ShortSpends t tx)
    (first : r 11 = if tx.Coinbase then 1#64 else 0#64)
    (hash : r 13 = if flags.p2sh then 1#64 else 0#64)
    (segwit : r 14 = if flags.witness then 1#64 else 0#64) :
    Leads G.p G.lib ⟨btcdRV64ConnectSigCostBase, r, m⟩
      (Returned G ⟨btcdRV64ConnectSigCostBase, r, m⟩ ([(r 2 + 8#64, 32)] ++ hs) (sigCost G tx)
        (CostResult G S V m p bs txs hs t n (t.costOf? flags tx))) := by
  have pool := ready.pool able apart (n := 240) (by omega) rfl
  have ready' := ready.known
  have thread_ := ready.thread
  have box := coins.box one two
  have msg := box.msg
  have head := box.shown
  have head' := box.own
  clear ready able apart
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ := code
  go_start 240
  replace now := now.widen (hs := hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  have away' : Separate (costWrites (r 2) 32) [(r 12, 8)] := by
    refine ⟨?_, ?_, trivial⟩ <;> simp only [List.cons_append, List.nil_append] <;> region
  go_run
  go_keep pool leads_countTx (tx := tx) lib.rt lib.tokens gl.table with q₁ m₁ count
  · exact Nat.le_add_right _ _
  · have := script_size_le tx
    exact ⟨fun x mem => by have := this.1 x mem; omega, fun x mem => by have := this.2 x mem; omega⟩
  · exact Nat.le_add_right _ _
  rw [show sigCost G tx - countCost G tx = scriptHashCost G tx + scriptHashCost G tx from
    Nat.add_sub_cancel_left _ _] at now
  replace coins := coins.same lib.maps bytes
  go_run
  simp only [flag_byte, shift_four]
  have rest : ∀ (q : Nat → Word) (heap : Memory) (new hs' : List (Word × Nat)) (k : Nat),
      scriptHashCost G tx ≤ k →
      CostState G S V ⟨r 2, (r 2 + 8#64, 32) :: hs, sigCost G tx, m⟩ (r 2) (r 12) 32
        (G.deep + 632) new k p bs txs hs' t n heap → CostKept r p heap →
      q 2 = r 2 + 18446744073709551376#64 → q 27 = G.thread →
      q 5 = BitVec.ofNat 64 (t.scriptCost flags tx) →
      (¬flags.p2sh ∨ tx.Coinbase ∨ t.HasCoins (slots tx)) →
      readLE heap (r 2 + 16#64) 1 = (if tx.Coinbase then 1#64 else 0#64) →
      readLE heap (r 2 + 33#64) 1 = (if flags.witness then 1#64 else 0#64) →
      (∀ s ∈ hs', Fresh G m heap hs s) → Leads G.p G.lib ⟨0x2f799e#64, q, heap⟩
        (Returned G ⟨btcdRV64ConnectSigCostBase, r, m⟩ ((r 2 + 8#64, 32) :: hs) (sigCost G tx)
          (CostResult G S V m p bs txs hs t n (t.costOf? flags tx))) := by
    intro q heap new hs' k cheap state kept top thread at5 ok one' two' old
    rw [CoinTable.costOf?, ite_eq_right fun no => ok.elim (fun off => off no.1) no.2]
    exact leads_costRest lib gl box one two small many short (by omega) cheap frame args away' view
      link thread_ state kept top thread at5 one' two' old
  by_cases on : flags.p2sh = true
  · rw [ite_eq_left on, ite_eq_right (by decide)]
    go_run
    refine leads_renew now pool .nil (fun _ _ => away_nil) (leads_hashCount (hs := hs) (n := n)
      (t := t) (p := p) (bs := bs) (txs := txs) (i := i) (tx := tx) lib gl
      ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ ?ready pool.able
      ?_ ?_ ?_ ?_ ?coins ?_ two small many ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?after
    case coins => exact coins.same lib.maps (pool.same
      (w := [(r 2 + 18446744073709551376#64, 240)]) (by region) (by region))
    case after =>
      go_next q₂ m₂ ⟨renew, -, -, verdict, count₂, hs', coins, fresh⟩
      obtain ⟨pool, -, old⟩ := renew hs' fresh
      by_cases ok : tx.Coinbase ∨ t.HasCoins (slots tx)
      · replace verdict := verdict.1 ok
        replace count₂ := count₂ ok
        go_run 0x76
        refine rest _ m₂ [] hs' _ ?_ ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
          connect⟩, now, pool, coins⟩ ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ (.inr ok) ?_ ?_ old
        · omega
        case refine_8 =>
          simp only [↓readPut]
          rw [← BitVec.ofNat_add, shift_four, CoinTable.scriptCost, ite_eq_left on]
        all_goals simp only [↓readPut, readMemory]
        all_goals exact stored_flag _
      · replace verdict := verdict.2 ok
        go_run
        go_return
        rw [CoinTable.costOf?, ite_eq_left ⟨on, ok⟩]
        exact ⟨⟨rfl, rfl⟩, hs', coins, old⟩
    case ready =>
      refine now.ready_pool pool ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try go_side
    case refine_1 => exact (pool.less (qs := [(r 12, 8)]) (by region)).away
    case refine_4 => simp only [↓readPut, readMemory]
    case refine_6 =>
      simp only [↓readPut]
      rw [flag_byte]
    all_goals go_side
  · rw [ite_eq_right on, ite_eq_left (by rfl)]
    refine rest _ m₁ [] hs _ (Nat.le_add_right _ _)
      ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool, coins⟩
      ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ (.inl on) ?_ ?_ (pool.fresh m)
    case refine_7 => simp only [↓readPut, CoinTable.scriptCost, ite_eq_right on, Nat.add_zero]
    all_goals simp only [↓readPut, readMemory]
    all_goals exact stored_flag _

end BtcLean.Impl.ISA.RV64.Chain
