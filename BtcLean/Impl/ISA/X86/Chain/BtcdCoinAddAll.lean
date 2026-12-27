import BtcLean.Impl.ISA.X86.Chain.BtcdCoinAddLoop
import BtcLean.Impl.ISA.X86.Chain.Go.Join
import BtcLean.Impl.ISA.X86.Chain.Go.LastIndex

/-!
  # Adding all outputs of a transaction to a coin view of btcd on x86-64

  Checked claims:
  * `leads_coinAddAll`: `(*UtxoViewpoint).AddTxOuts` adds the outputs that Core adds too.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able CoinMapView CoinsIn Constant Fresh Given IdsAt Now Pool boxCells
  same_trans)
open BtcLean.Impl.ISA.RV64.Chain (coinbase_slots null_parts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {t : CoinTable} {n height : Nat} {p : Word} {cs : List (Word × Nat)}
  {g : Flags} {fs : Word}

/-- Adding `k` coins to a view with at most `n` entries takes at most this much. -/
def addCost (G : Program) (V : CoinMapView) (k n : Nat) : Nat := k * (3 * G.fee + V.total (n + k))

set_option maxRecDepth 65536 in
/-- The view is at RAX and the btcutil.Tx is at RBX. RCX has the height. -/
theorem leads_coinAddAll {bs : List Word} {vs : List (Word × Nat)} {txs : List Tx} {tx : Tx}
    {i : Nat} (rt : Runtime G) (tokens : TokenLibrary G) (blocks : BlockLibrary G)
    (msg : MessageLibrary G) (lib : CoinMapLibrary G V) (table : OpcodeRecords G S)
    (type : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType) (gl : Globals G S)
    (types : BtcdTypes S) (types' : MerkleTypes S)
    (sigs : Linked G.p BtcdSigOpsAMD64.image m) (scripts : Linked G.p BtcdScriptAMD64.image m)
    (merkle : Linked G.p BtcdMerkleAMD64.image m) (sizes : Linked G.p BtcdSizesAMD64.image m)
    (code : Linked G.p BtcdCoinsAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] ([(r 0, 8)] ++ (cs ++ (boxCells bs ++ vs)))
      (G.deep + 632) (idCost G tx + addCost G V tx.body.outputs.val.length n))
    (able : ∀ s ∈ cs ++ (boxCells bs ++ vs), Able G.base S s)
    (apart : ∀ s ∈ cs ++ (boxCells bs ++ vs), Away s [(r 4, 8), (r 0, 8)])
    (far : ∀ s ∈ cs, Away s (boxCells bs ++ vs))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (view : Shown (reads G.p) 8 (r 0, 8)) (map : readLE m (r 0) 8 = p)
    (coins : CoinsIn G.base S V m p cs t n) (ids : IdsAt G.base S m bs vs txs)
    (one : bs[i]? = some (r 3)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (at_ : r 1 = BitVec.ofNat 64 height) (low : height < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64CoinAddAllBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CoinAddAllBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 24)] ++ (cs ++ (boxCells bs ++ vs)))
        (idCost G tx + addCost G V tx.body.outputs.val.length n) fun _ heap => ∃ cs' vs',
          CoinsIn G.base S V heap p cs' (t.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates)
            (n + tx.body.outputs.val.length) ∧ IdsAt G.base S heap bs vs' txs ∧
          (∀ s ∈ cs', Fresh G.base m heap cs s) ∧ (∀ s ∈ cs', Away s (boxCells bs ++ vs')) ∧
          ∀ s ∈ boxCells bs ++ vs', Fresh G.base m heap (boxCells bs ++ vs) s) := by
  have pool := ready.pool able apart (n := 144) (by omega) rfl
  have ready' := ready.known
  have box := ids.box one two
  have head : Shown (reads G.p) 8 _ := box.shown
  have head' := box.own
  have body : Shown (reads G.p) 8 _ := box.msg.shown
  have body' := box.msg.own
  have outs := box.msg.outputs
  have count := box.msg.outs.len
  simp only [BitVec.add_assoc, addLiterals] at count
  clear ready able apart
  xgo_start 136
  replace now := now.widen (hs := cs ++ (boxCells bs ++ vs))
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run 49
  xgo_join pool 0x7bfaee [2 ↦ if tx.Coinbase then 1#64 else 0#64, 3 ↦ r 3] with q heap
  · have lt := box.msg.ins.small
    have len := box.msg.ins.len
    have rows := box.msg.inputs
    simp only [BitVec.add_assoc, addLiterals] at len
    have tell := coinbase_slots tx
    generalize slots tx = xs at *
    have single : BitVec.ofNat 64 xs.length = 1#64 ↔ xs.length = 1 := by
      rw [← BitVec.toNat_inj]
      simp only [BitVec.toNat_ofNat]
      omega
    xgo_run
    refine leads_branch (fun one => ?_) fun more => ?_
    · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (single.mp one)
      obtain ⟨shown', inside, one, rest⟩ := rows
      have vout := one.index
      have bytes : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
      replace shown' : Shown (reads G.p) 8 _ := shown'
      have shownx : Shown (reads G.p) 8 _ := one.shown
      have ownx := one.own
      xgo_run
      simp only [last_index]
      refine leads_branch (fun last => ?_) fun other => ?_
      · xgo_run
        xgo_keep pool blocks.texts x.input.prevout.txid.bytes (List.replicate 32 0) with q heap eq
        · rw [bytes]
        · exact one.hash
        · exact gl.zeroHash
        · rw [bytes, List.length_replicate]
        by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
        · rw [ite_eq_left zero] at eq
          rw [ite_eq_left (tell.mpr ⟨x, rfl, (null_parts _).mpr ⟨last, zero⟩⟩)]
          xgo_run
          rw [ite_eq_left (by rw [flip_byte, eq]; decide)]
          xgo_run 142
          xgo_joined_call pool
        · rw [ite_eq_right zero] at eq
          rw [ite_eq_right (tell.not.mpr (by
            rintro ⟨y, eq', null⟩
            cases eq'
            exact zero ((null_parts _).mp null).2))]
          xgo_run
          rw [ite_eq_right (by rw [flip_byte, eq]; decide)]
          xgo_run 142
          xgo_joined_call pool
      · rw [ite_eq_right (tell.not.mpr (by simp [null_parts, other]))]
        xgo_run 142
        xgo_joined pool
    · rw [ite_eq_right (tell.not.mpr (by
        rintro ⟨y, rfl, -⟩
        exact more (single.mpr rfl)))]
      xgo_run 142
      xgo_joined pool
  replace coins := coins.same lib fun s mem => bytes s (List.mem_append_left _ mem)
  replace ids := ids.same fun s mem => bytes s (List.mem_append_right _ mem)
  clear bytes
  xgo_run
  have far' : ∀ s ∈ boxCells bs ++ vs, Away s cs := fun s one t two => (far t two s one).symm
  refine leads_askId (tx := tx) (i := i) now pool.split.2 pool.split.1 far' ?ids rt msg types
    types' merkle sizes ?one two small ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?onward
  case ids =>
    refine ids.same (pool.split.2.same (w := [(r 4 + 18446744073709551472#64, 144)]) ?_ ?_) <;>
      xgo_side
  case one => simpa only [↓readPut] using one
  case onward =>
    clear pool
    xgo_next q mid ⟨pool, bytes, ⟨more, ids, ⟨pool', far', fresh⟩, mem⟩, shown, value⟩
    have clear := pool'.away _ (List.mem_append_right _ mem)
    xgo_run 321
    refine leads_have (fun heap => Changes [(r 4 + 18446744073709551472#64, 144)] mid heap ∧
      Symbolic.Bytes heap (r 4 + 18446744073709551548#64) tx.txid.bytes) ⟨by region, ?_⟩
      fun ⟨stores, key⟩ => ?_
    · refine value.copy (n := 32) (Hash256.length_val _).le ?_
      copy_halves 8
    have kept := pool.same (by region) stores
    have kept' := pool'.same (by region) stores
    obtain ⟨now, pools⟩ := now.commit (pool.join pool') (stores.mono (by simp))
    refine leads_addEach (V := V) (u := r) (base := decide tx.Coinbase) (height := height)
      (N := n + tx.body.outputs.val.length) (cs₀ := cs) (body := tx.body) rt tokens table lib
      type outs few short low ready' args view tx.body.outputs.val.length 0
      _ _ _ cs t n 0 (Nat.zero_add _) ⟨sigs, scripts, code⟩ (by xgo_midway) (now.cheaper ?_)
      pools.split.1 pools.split.2 (fun s one t two => (far' t two s one).symm)
      (pools.split.1.fresh m)
      (coins.same lib fun s mem => same_trans (bytes s mem) (kept s mem)) le_rfl
      ⟨?_, ?_, ?_, ?_, key, ?_, ?_⟩ ?_ ?_ ?_ ?_ fun v last cs' same coins fresh' far held =>
        ⟨cs', vs ++ more, coins, ids.same fun s mem => same_trans (kept' s mem) (same s mem),
          fresh', far, fun s mem => (fresh s mem).last (held s mem)⟩
    case refine_1 => simp only [addCost]; omega
    case refine_4 => simp only [readMemory, decide_eq_true_eq]; split <;> rfl
    case refine_5 => simp only [readMemory]; exact height_kept low
    all_goals first | simp only [↓readPut] | simp only [readMemory]
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
