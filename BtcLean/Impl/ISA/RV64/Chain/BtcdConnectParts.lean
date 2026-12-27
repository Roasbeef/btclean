import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinSpend

/-!
  # The parts of btcd's connectTransaction on RV64

  Checked claims:
  * `leads_connectCoinbase`: the inlined test for a coinbase.
  * `leads_connectPut`: the function adds the outputs and returns no error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r u : Nat → Word} {m start heap : Memory}
  {n height : Nat} {p x v b y : Word} {hs zs ws new : List (Word × Nat)}
  {A : Activation} {depth k cost i e : Nat} {bs : List Word} {txs : List Tx} {tx : Tx}
  {t : CoinTable} {l : List Coin}

set_option maxRecDepth 65536 in
/-- The test for a coinbase in `connectTransaction`. Its result is in X5. -/
theorem leads_connectCoinbase (lib : BlockLibrary G)
    (gl : Globals G S) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdCoinsRV64.image m)
    (now : Now G S A (x + 18446744073709551432#64) depth (connectTxWrites x) (connectTxHolds x v)
      new k m)
    (pool : Pool G S A (x + 18446744073709551432#64) (connectTxHolds x v) hs m)
    (deep : G.deep ≤ depth)
    (_ : Owned G.p.readable G.p.writable 8 (x + 18446744073709551432#64, 184))
    (args : Owned G.p.readable G.p.writable 8 (x + 8#64, 32)) (box : BoxAt G S b tx)
    (low : height < 2 ^ 31) (top : r 2 = x + 18446744073709551432#64) (thread : r 27 = G.thread)
    (at10 : r 10 = v) (at11 : r 11 = b) (at12 : r 12 = BitVec.ofNat 64 height) (at13 : r 13 = y)
    (saved : readLE m (x + 8#64) 8 = v) (saved' : readLE m (x + 16#64) 8 = b)
    (at_ : readLE m (x + 24#64) 4 = BitVec.ofNat 64 height)
    (list : readLE m (x + 32#64) 8 = y) :
    Leads G.p G.lib ⟨0x2f24b6#64, r, m⟩ (Meet G S A (x + 18446744073709551432#64) depth
      (connectTxWrites x) (connectTxHolds x v) new hs k m m 0x2f2514#64 fun q =>
        q 2 = x + 18446744073709551432#64 ∧ q 27 = G.thread ∧
          q 5 = (if tx.Coinbase then 1#64 else 0#64) ∧ q 10 = v ∧ q 11 = b ∧
          q 12 = BitVec.ofNat 64 height ∧ q 13 = y) := by
  delta connectTxWrites connectTxHolds at *
  have msg := box.msg
  have shown := msg.shown
  have within := msg.own
  have shown' := box.shown
  have within' := box.own
  have still := now.world.still
  have skirts := now.skirts
  have len := msg.ins.len
  have lt := msg.ins.small
  have rows := msg.inputs
  simp only [BitVec.add_assoc, addLiterals] at len
  have tell := coinbase_slots tx
  have keep := signed_height low
  generalize slots tx = xs at *
  have single : BitVec.ofNat 64 xs.length + 18446744073709551615#64 = 0#64 ↔ xs.length = 1 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  go_run
  refine leads_branch (fun one => ?_) fun more => ?_
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (single.mp one)
    obtain ⟨shown', inside, one, rest⟩ := rows
    have vout := one.index
    have size : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
    have shownx := one.shown
    have ownx := one.own
    have mask : 18446744073709551615#64 >>> 32 = 4294967295#64 := by decide
    go_run
    rw [mask]
    refine leads_branch (fun last => ?_) fun other => ?_
    · go_run
      go_keep pool lib.texts x.input.prevout.txid.bytes (List.replicate 32 0) with q heap eq
      · rw [size]
      · exact one.hash
      · exact gl.zeroHash
      · rw [size, List.length_replicate]
      by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
      · rw [ite_eq_left zero] at eq
        go_run 0x94
        refine .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut], ?_, by
          simp only [↓readPut], by simp only [↓readPut], by simpa only [↓readPut] using keep, by
            simp only [↓readPut]⟩, now, spares, pool, bytes⟩
        rw [ite_eq_left (tell.mpr ⟨x, rfl, (null_parts _).mpr ⟨last, zero⟩⟩)]
        simp only [↓readPut]
      · rw [ite_eq_right zero] at eq
        go_run 0x94
        refine .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut], ?_, by
          simp only [↓readPut], by simp only [↓readPut], by simpa only [↓readPut] using keep, by
            simp only [↓readPut]⟩, now, spares, pool, bytes⟩
        rw [ite_eq_right]
        · simp only [↓readPut]
        · rw [tell]
          rintro ⟨y, eq', null⟩
          cases eq'
          exact zero ((null_parts _).mp null).2
    · go_run 0x94
      refine now.met_keep pool (by region) (by region) ⟨by simp only [↓readPut],
        by simp only [↓readPut], ?_, by simp only [↓readPut], by simp only [↓readPut],
        by simp only [↓readPut], by simp only [↓readPut]⟩ rfl
      rw [ite_eq_right]
      · simp only [↓readPut]
      · rw [tell]
        simp [null_parts, other]
  · go_run 0x94
    refine now.met_keep pool (by region) (by region) ⟨by simp only [↓readPut],
      by simp only [↓readPut], ?_, by simp only [↓readPut], by simp only [↓readPut],
      by simp only [↓readPut], by simp only [↓readPut]⟩ rfl
    rw [ite_eq_right]
    · simp only [↓readPut]
    · rw [tell]
      rintro ⟨y, rfl, -⟩
      exact more (single.mpr rfl)

set_option maxRecDepth 65536 in
/-- The function adds the outputs of the transaction and returns no error. The code does this at
two places. -/
theorem leads_connectPut {at_ : Word} {claim : (Nat → Word) → Memory → Prop}
    (lib : CoinRuntime G V) (gl : CoinInputs G S) (here : at_ = 0x2f2530#64 ∨ at_ = 0x2f26de#64)
    (state : SpendState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 10) depth new k p bs txs hs zs (u 13)
      n t l e m) (far : ∀ s ∈ hs, Away s zs)
    (one : bs[i]? = some (u 11)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31) (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (deep : G.deep + 584 ≤ depth)
    (cheap : idCost G tx + addCost G V tx.body.outputs.val.length n ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551432#64, 184))
    (view : Shown G.p.readable 8 (u 10, 8))
    (away : Away (u 2 + 18446744073709551432#64, 184) [(u 2 + 8#64, 32), (u 10, 8)])
    (top : r 2 = u 2 + 18446744073709551432#64) (thread : r 27 = G.thread) (at10 : r 10 = u 10)
    (at11 : r 11 = u 11) (at12 : r 12 = BitVec.ofNat 64 height)
    (back : readLE m (u 2 + 18446744073709551432#64) 8 = u 1) (map : readLE m (u 10) 8 = p)
    (finish : ∀ q last hs', q 10 = 0#64 → q 11 = 0#64 →
      BlockCoins G S V last p bs txs hs' (t.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates)
        (n + tx.body.outputs.val.length) → SpentAt G S last (u 13) zs l e →
      (∀ s ∈ hs', Fresh G start last hs s) → (∀ s ∈ hs', Away s zs) →
      (∀ s ∈ zs, Held G (u 2 + 18446744073709551432#64) last s) → claim q last) :
    Leads G.p G.lib ⟨at_, r, m⟩
      (Returned G ⟨btcdRV64CoinConnectBase, u, start⟩ ws cost claim) := by
  obtain ⟨code, now, pool, coins, spent⟩ := state
  have code' := code.coins
  delta connectTxWrites connectTxHolds at *
  have still := now.world.still
  have skirts := now.skirts
  rcases here with rfl | rfl
  all_goals
    go_run
    refine leads_callAddAll lib gl now pool.split.1 pool.split.2 far code coins one two small few
      short low ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep ?_ ?_ ?_ ?_ cheap ?_ view map ?_ ?_
    case refine_14 =>
      clear pool coins
      go_next q heap ⟨other, bytes, hs', coins, pool, far', fresh⟩
      go_run
      go_return
      exact finish _ _ hs' (by simp only [↓readPut]) (by simp only [↓readPut]) coins
        (spent.same bytes) fresh far' other.held
    all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
