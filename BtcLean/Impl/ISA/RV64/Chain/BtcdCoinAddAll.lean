import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinAddLoop

/-!
  # Adding all outputs of a transaction to a coin view of btcd on RV64

  Checked claims:
  * `leads_coinAddAll`: `(*UtxoViewpoint).AddTxOuts` adds the outputs that Core adds too.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {t : CoinTable} {n height : Nat} {p : Word} {cs : List (Word × Nat)}

/-- Adding `k` coins to a view with at most `n` entries takes at most this much. -/
def addCost (G : Program) (V : CoinMapView) (k n : Nat) : Nat := k * (3 * G.fee + V.total (n + k))

set_option maxRecDepth 65536 in
/-- The view is at X10 and the btcutil.Tx is at X11. X12 has the height. -/
theorem leads_coinAddAll {bs : List Word} {vs : List (Word × Nat)} {txs : List Tx} {tx : Tx}
    {i : Nat} (rt : Runtime G) (tokens : TokenLibrary G) (blocks : BlockLibrary G)
    (msg : MessageLibrary G) (lib : CoinMapLibrary G V) (table : OpcodeRecords G S)
    (type : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType) (gl : Globals G S)
    (types : BtcdTypes S) (types' : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (reads : Linked G.p BtcdIndexRV64.image m)
    (sigs : Linked G.p BtcdSigOpsRV64.image m) (scripts : Linked G.p BtcdScriptRV64.image m)
    (merkle : Linked G.p BtcdMerkleRV64.image m) (sizes : Linked G.p BtcdSizesRV64.image m)
    (code : Linked G.p BtcdCoinsRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] ([(r 10, 8)] ++ (cs ++ (boxCells bs ++ vs)))
      (G.deep + 584) (idCost G tx + addCost G V tx.body.outputs.val.length n))
    (able : ∀ s ∈ cs ++ (boxCells bs ++ vs), Able G S s)
    (apart : ∀ s ∈ cs ++ (boxCells bs ++ vs), Away s [(r 10, 8)])
    (far : ∀ s ∈ cs, Away s (boxCells bs ++ vs))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (view : Shown G.p.readable 8 (r 10, 8)) (map : readLE m (r 10) 8 = p)
    (coins : CoinsIn G S V m p cs t n) (ids : IdsAt G S m bs vs txs)
    (one : bs[i]? = some (r 11)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (at_ : r 12 = BitVec.ofNat 64 height) (low : height < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64CoinAddAllBase, r, m⟩
      (Returned G ⟨btcdRV64CoinAddAllBase, r, m⟩
        ([(r 2 + 8#64, 24)] ++ (cs ++ (boxCells bs ++ vs)))
        (idCost G tx + addCost G V tx.body.outputs.val.length n) fun _ heap => ∃ cs' vs',
          CoinsIn G S V heap p cs' (t.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates)
            (n + tx.body.outputs.val.length) ∧ IdsAt G S heap bs vs' txs ∧
          (∀ s ∈ cs', Fresh G m heap cs s) ∧ (∀ s ∈ cs', Away s (boxCells bs ++ vs')) ∧
          ∀ s ∈ boxCells bs ++ vs', Fresh G m heap (boxCells bs ++ vs) s) := by
  have pool := ready.pool able apart (n := 136) (by omega) rfl
  have ready' := ready.known
  have box := ids.box one two
  have head := box.shown
  have head' := box.own
  have body := box.msg.shown
  have body' := box.msg.own
  have outs := box.msg.outputs
  have count := box.msg.outs.len
  simp only [BitVec.add_assoc, addLiterals] at count
  clear ready able apart
  go_start 136
  replace now := now.widen (hs := cs ++ (boxCells bs ++ vs))
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run 0x30
  refine leads_name (fun mid => (Now G S _ _ _ _ _ _ _ mid ∧ Pool G S _ _ _ _ mid) ∧
    (CoinsIn G S V mid p cs t n ∧ IdsAt G S mid bs vs txs) ∧ (Linked G.p BtcdJumpsRV64.image mid ∧
    Linked G.p BtcdIndexRV64.image mid ∧ Linked G.p BtcdSigOpsRV64.image mid ∧
    Linked G.p BtcdScriptRV64.image mid ∧ Linked G.p BtcdMerkleRV64.image mid ∧
    Linked G.p BtcdSizesRV64.image mid ∧ Linked G.p BtcdCoinsRV64.image mid) ∧
    readLE mid (r 2 + 18446744073709551480#64) 8 = r 1 ∧ readLE mid (r 2 + 8#64) 8 = r 10 ∧
    readLE mid (r 2 + 16#64) 8 = r 11 ∧ readLE mid (r 2 + 24#64) 4 = BitVec.ofNat 64 height ∧
    readLE mid (r 10) 8 = p) ⟨⟨now.stores ?_, pool.stores now.able ?_⟩, ⟨coins.same lib ?_,
      ids.same ?_⟩, ⟨jumps, reads, sigs, scripts, merkle, sizes, code⟩, ?_, ?_, ?_, ?_, ?_⟩ ?_
  case refine_10 =>
    clear now pool coins ids jumps reads sigs scripts merkle sizes code map
    intro mid ⟨⟨now, pool⟩, ⟨coins, ids⟩, ⟨jumps, reads, sigs, scripts, merkle, sizes, code⟩,
      back, saved, saved', at_, map⟩
    refine leads_meet_keep now pool
      (leads_addCoinbase (x := r 2) (v := r 10) (b := r 11) blocks gl jumps code
        now pool (by omega) frame args box ?_ ?_ ?_ saved saved') ?_
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]
    intro q heap ⟨top, thread', flag, at11⟩ now still spares pool bytes frozen
    replace coins := coins.same lib fun s mem => bytes s (List.mem_append_left _ mem)
    replace ids := ids.same fun s mem => bytes s (List.mem_append_right _ mem)
    clear bytes
    rv_transport frozen
    have skirts := now.skirts
    go_run
    refine leads_askId now pool.split.2 pool.split.1 (fun s one t two => (far t two s one).symm)
      ?ids rt msg types types' jumps merkle sizes (i := i) ?one two small ?stores ?link ?top ?thread
      ?deep ?sub ?use ?inner ?cheap ?spill ?next
    case ids =>
      refine ids.same (pool.split.2.same
        (w := [(r 2 + 18446744073709551480#64, 136)]) ?_ ?_) <;> go_side
    case one => simpa only [↓readPut] using one
    case next =>
      clear pool
      go_next q mid' ⟨pool, bytes, ⟨more, ids, ⟨pool', far', fresh⟩, mem⟩, shown, value⟩
      have clear := pool'.away _ (List.mem_append_right _ mem)
      go_run 0xc6
      go_copy heap
      have key : Symbolic.Bytes heap (r 2 + 18446744073709551556#64) tx.txid.bytes :=
        fun i lt => (copy i (by simpa using lt)).trans
          (value.same (Hash256.length_val _) (by region) i lt)
      go_run 0x198
      have stores : Changes [(r 2 + 18446744073709551480#64, 136)] mid'
        (Btcd.RiscV.storeLE 8 heap (r 2 + 18446744073709551600#64)
          (BitVec.ofNat 64 tx.body.outputs.val.length)) := by region
      have kept := pool.same (by region) stores
      have kept' := pool'.same (by region) stores
      obtain ⟨now, pools⟩ := now.commit (pool.join pool') (stores.mono (by simp))
      refine leads_addEach (V := V) (u := r) (base := decide tx.Coinbase) (height := height)
        (N := n + tx.body.outputs.val.length) (cs₀ := cs) (body := tx.body) rt tokens table lib
        type outs few short low link thread frame args view away ?_ tx.body.outputs.val.length 0
        _ _ cs t n 0 (Nat.zero_add _) ⟨jumps, reads, sigs, scripts, code⟩ (now.cheaper ?_)
        pools.split.1 pools.split.2 (fun s one t two => (far' t two s one).symm)
        (pools.split.1.fresh m)
        (coins.same lib fun s mem => same_trans (bytes s mem) (kept s mem)) le_rfl
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ fun v last cs' same coins fresh' far held =>
          ⟨cs', vs ++ more, coins, ids.same fun s mem => same_trans (kept' s mem) (same s mem),
            fresh', far, fun s mem => (fresh s mem).last (held s mem)⟩
      case refine_2 => simp only [addCost]; omega
      case refine_4 => simp only [↓readPut]; exact thread.symm
      case refine_8 => simp only [readMemory, decide_eq_true_eq]; split <;> rfl
      case refine_10 => exact key.same (Hash256.length_val _) (by region)
      case refine_14 =>
        simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]
      all_goals first | simp only [↓readPut] | simp only [readMemory] | go_side
    all_goals go_side
  case refine_3 =>
    refine fun s mem => pool.same (w := [(r 2 + 18446744073709551480#64, 136),
      (r 2 + 8#64, 24)]) ?_ ?_ s (List.mem_append_left _ mem) <;> go_side
  case refine_4 =>
    refine fun s mem => pool.same (w := [(r 2 + 18446744073709551480#64, 136),
      (r 2 + 8#64, 24)]) ?_ ?_ s (List.mem_append_right _ mem) <;> go_side
  case refine_8 =>
    simp only [readMemory]
    exact height_stored low
  all_goals first | simp only [readMemory] | go_side

end BtcLean.Impl.ISA.RV64.Chain
