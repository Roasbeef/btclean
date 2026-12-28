import BtcLean.Impl.ISA.RV64.Chain.BtcdSequenceEach
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxCoinbase
import BtcLean.Impl.ISA.RV64.Chain.Go.Compare

/-!
  # The body of btcd's calcSequenceLock on RV64

  Checked claims:
  * `leads_lockBody`: after the question about the deployment, the function computes the lock of
    the transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs ks : List (Word × Nat)} {cost depth k n i : Nat} {p a : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {h : BlockHeader} {l : List BlockHeader}
  {claim : (Nat → Word) → Memory → Prop}

/-- What the function keeps on its stack before the loop. -/
structure LockSaved (u : Nat → Word) (a : Word) (p : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551392#64) 8 = u 1
  /-- The block. -/
  node : readLE m (u 2 + 16#64) 8 = u 11
  /-- The transaction. -/
  tx : readLE m (u 2 + 24#64) 8 = u 12
  /-- The view. -/
  view : readLE m (u 2 + 32#64) 8 = u 13
  /-- The lock. -/
  lock : readLE m (u 2 + 18446744073709551520#64) 8 = a
  /-- The map of the view. -/
  map : readLE m (u 13) 8 = p

set_option maxRecDepth 65536 in
/-- X5 says whether the deployment is active. -/
theorem leads_lockBody (lib : CoinRuntime G V) (sort : SortLibrary G) (gl : SequenceInputs G S)
    (deep : G.deep + 72 ≤ depth)
    (cheap : tx.body.inputs.val.length * (3 * G.fee + 176) ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551392#64, 224))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (obj : Owned G.p.readable G.p.writable 8 (a, 16))
    (clear : Away (a, 16) [(u 2 + 18446744073709551392#64, 224), (u 2 + 8#64, 40), (u 13, 8)])
    (away : Separate [(u 2 + 18446744073709551392#64, 224), (u 2 + 8#64, 40)] [(u 13, 8)])
    (view : Shown G.p.readable 8 (u 13, 8)) (link : (u 1).toNat % 2 = 0)
    (thread' : u 27 = G.thread)
    (node : ChainAt G S (u 11) (h :: l)) (some : l ≠ [])
    (one : bs[i]? = Option.some (u 12)) (two : txs[i]? = Option.some tx)
    (many : tx.body.inputs.val.length < 2 ^ 31) (pos : 0 < tx.body.inputs.val.length)
    (known : ¬tx.Coinbase → ∀ o ∈ tx.body.spends, (t.entry o).isSome ∧ t.heightAt o ≤ l.length)
    (low : l.length + 65536 ≤ 2 ^ 31) {on : Prop} [Decidable on] {q : Nat → Word} {heap : Memory}
    (state : LockState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) a depth k p bs txs hs ks t n heap)
    (saved : LockSaved u a p heap) (lock : SequenceLockAt heap a (-1, -1))
    (top : q 2 = u 2 + 18446744073709551392#64) (thread : q 27 = G.thread)
    (at5 : q 5 = if on then 1#64 else 0#64) (at10 : q 10 = a)
    (finish : ∀ q last,
      LockState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) a depth 0 p bs txs hs ks t n last →
      SequenceLockAt last a (t.lockOf on l tx) → (∀ s ∈ hs ++ ks, Same s heap last) → q 10 = a →
      q 11 = 0#64 → claim q last) :
    Leads G.p G.lib ⟨0x2de81e#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectSequenceBase, u, start⟩ ws cost claim) := by
  have spends : tx.body.inputs.val = (slots tx).map (·.input) := (slots_inputs tx).symm
  have known' (no : ¬tx.Coinbase) : ∀ x ∈ slots tx, (t.entry x.input.prevout).isSome ∧
      t.heightAt x.input.prevout ≤ l.length := fun x mem => known no _ (by
    rw [TxBody.spends, spends, List.map_map]
    exact List.mem_map_of_mem (f := (·.prevout) ∘ (·.input)) mem)
  have none (off : tx.Coinbase ∨ ¬on ∨ tx.body.version.toNat < 2) (q : Nat → Word) (heap' : Memory)
      (state : LockState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) a depth k p bs txs hs ks t n
        heap') (saved : LockSaved u a p heap') (lock : SequenceLockAt heap' a (-1, -1))
      (same : ∀ s ∈ hs ++ ks, Same s heap heap')
      (top : q 2 = u 2 + 18446744073709551392#64) (thread : q 27 = G.thread) (at10 : q 10 = a) :
      Leads G.p G.lib ⟨0x2de8b0#64, q, heap'⟩
        (Returned G ⟨btcdRV64ConnectSequenceBase, u, start⟩ ws cost claim) := by
    have state' := state
    obtain ⟨⟨⟨-, connect⟩, -⟩, now, pool, coins⟩ := state
    obtain ⟨back, -⟩ := saved
    delta lockWrites lockHolds at *
    go_run
    go_return
    exact finish _ _ ⟨state'.code, state'.now.cheaper (Nat.zero_le _), pool, coins⟩
      (CoinTable.lockOf_off off ▸ lock) same (by simp only [↓readPut]) (by simp only [↓readPut])
  have box := state.coins.box one two
  have msg := box.msg
  have head := box.shown
  have head' := box.own
  have body := msg.shown
  have body' := msg.own
  have ins := msg.inputs
  have count := msg.ins.len
  have version := msg.version
  simp only [BitVec.add_assoc, addLiterals] at count
  have length : (slots tx).length = tx.body.inputs.val.length := by
    rw [← slots_inputs, List.length_map]
  have state' := state
  have saved' := saved
  obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
    pool, coins⟩ := state
  obtain ⟨back, node_, tx_, view_, lock_, map⟩ := saved
  delta lockWrites lockHolds at *
  have away' := away
  obtain ⟨clear', clear'', -⟩ := away'
  simp only [List.cons_append, List.nil_append] at clear' clear''
  have still := now.world.still
  have skirts := now.skirts
  go_run
  rw [show (BitVec.ofNat 64 tx.body.version.toNat).toNat = tx.body.version.toNat by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := tx.body.version.toNat_lt; omega)]]
  refine leads_branch (fun old => ?_) fun new => ?_
  · refine none (.inr (.inr old)) _ heap state' saved' lock (fun _ _ _ _ => rfl) ?_ ?_ ?_
    all_goals simp only [↓readPut]
  by_cases yes : on
  swap
  · rw [ite_eq_right yes] at at5
    go_run 0x118
    refine none (.inr (.inl yes)) _ heap state' saved' lock (fun _ _ _ _ => rfl) ?_ ?_ ?_
    all_goals simp only [↓readPut]
  rw [ite_eq_left yes] at at5
  have first (coinbase : tx.Coinbase) (q : Nat → Word) (heap' : Memory)
      (state : LockState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) a depth k p bs txs hs ks t n
        heap') (saved : LockSaved u a p heap') (lock : SequenceLockAt heap' a (-1, -1))
      (same : ∀ s ∈ hs ++ ks, Same s heap heap')
      (top : q 2 = u 2 + 18446744073709551392#64) (thread : q 27 = G.thread) (at10 : q 10 = a)
      (at5 : q 5 = 1#64) :
      Leads G.p G.lib ⟨0x2de88e#64, q, heap'⟩
        (Returned G ⟨btcdRV64ConnectSequenceBase, u, start⟩ ws cost claim) := by
    have connect := state.code.connect
    go_run 0x118
    refine none (.inl coinbase) _ heap' state saved lock same ?_ ?_ ?_
    all_goals simp only [↓readPut]
  have other (no : ¬tx.Coinbase) (q : Nat → Word) (heap' : Memory)
      (state : LockState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) a depth k p bs txs hs ks t n
        heap') (saved : LockSaved u a p heap') (lock : SequenceLockAt heap' a (-1, -1))
      (same : ∀ s ∈ hs ++ ks, Same s heap heap')
      (top : q 2 = u 2 + 18446744073709551392#64) (thread : q 27 = G.thread) (at10 : q 10 = a)
      (at5 : q 5 = 0#64) (at7 : q 7 = S.data (u 12)) :
      Leads G.p G.lib ⟨0x2de88e#64, q, heap'⟩
        (Returned G ⟨btcdRV64ConnectSequenceBase, u, start⟩ ws cost claim) := by
    obtain ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now,
      pool, coins⟩ := state
    obtain ⟨back, node_, tx_, view_, lock_, map⟩ := saved
    obtain ⟨time_, height_⟩ := lock
    have still := now.world.still
    have skirts := now.skirts
    have low' := node.1.low
    have own' := node.1.own
    have shown' := node.1.shown
    have at_ := node.1.height
    go_run 0x142
    refine leads_name (fun mid => SequenceCode G.p mid ∧
      Changes [(u 2 + 18446744073709551392#64, 224)] heap' mid ∧
      LockKept u a p (slots tx).length mid ∧ SequenceLockAt mid a (-1, -1))
      ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, by region,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩ ?_
    case refine_10 =>
      clear jumps reads sigs scripts merkle sizes sanity code connect header back node_ tx_ view_
        lock_ map time_ height_
      intro mid ⟨code, stores, kept, lock⟩
      have one' := pool.same (w := [(u 2 + 18446744073709551392#64, 224)]) (by region) stores
      obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
      replace coins := coins.same lib.maps fun s mem => one' s (List.mem_append_left _ mem)
      refine leads_lockEach (xs := slots tx) (d := S.data (S.data (u 12) + 8#64)) lib sort gl deep
        frame args obj clear away view node some ins (by rw [length]; exact many)
        (fun x mem => (known' no x mem).1) (fun x mem => (known' no x mem).2) low (slots tx).length
        0 k (-1, -1) _ mid (Nat.zero_add _) (by rw [length]; exact cheap) ⟨code, now, pool, coins⟩
        kept lock (by decide) (by decide) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        fun q last state kept lock same' regs => ?_
      case refine_7 =>
        rw [List.drop_zero, ← spends, ← CoinTable.lockOf_on yes (Nat.le_of_not_lt new) no] at lock
        have state' := state
        obtain ⟨⟨⟨-, connect⟩, -⟩, now, pool, coins⟩ := state
        have back := kept.back
        have top := regs.top
        have thread := regs.thread
        have at10 := regs.lock
        delta lockWrites lockHolds at *
        go_run
        go_return
        exact finish _ _ state' lock (same_all same (same_all one' same'))
          (by simp only [↓readPut]) (by simp only [↓readPut])
      all_goals simp only [↓readPut]
      rw [Nat.mul_zero, BitVec.add_zero]
    all_goals simp only [readMemory]
    exact height_
  have pos' : 0 < (slots tx).length := by omega
  have single : BitVec.ofNat 64 (slots tx).length + 18446744073709551615#64 = 0#64 ↔
      (slots tx).length = 1 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  go_run
  refine leads_branch (fun nil => ?_) fun more => ?_
  · obtain ⟨x, only⟩ := List.length_eq_one_iff.mp (single.mp nil)
    have rows := ins
    rw [only] at rows
    obtain ⟨shown', inside, input, -⟩ := rows
    have vout := input.index
    have len_ : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
    have shownx := input.shown
    have ownx := input.own
    have mask : 18446744073709551615#64 >>> 32 = 4294967295#64 := by decide
    go_run
    rw [mask]
    refine leads_branch (fun last => ?_) fun more => ?_
    · go_run
      go_keep pool lib.blocks.texts x.input.prevout.txid.bytes (List.replicate 32 0)
        with q heap' eq
      · rw [len_]
      · exact input.hash
      · exact gl.coins.gl.zeroHash
      · rw [len_, List.length_replicate]
      obtain ⟨time_, height_⟩ := lock
      have state : LockState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) a depth k p bs txs hs ks t n
          heap' :=
        ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩, now, pool,
          coins.same lib.maps fun s mem => bytes s (List.mem_append_left _ mem)⟩
      have saved : LockSaved u a p heap' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
      have lock : SequenceLockAt heap' a (-1, -1) := by
        refine ⟨?_, ?_⟩ <;> simp only [readMemory]
        exact height_
      by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
      · rw [ite_eq_left zero] at eq
        go_run 0xf6
        refine first ((coinbase_slots tx).mpr ⟨x, only, (null_parts _).mpr ⟨last.symm, zero⟩⟩) _ _
          state saved lock bytes ?_ ?_ ?_ ?_
        all_goals simp only [↓readPut]
      · rw [ite_eq_right zero] at eq
        go_run 0xf6
        refine other (fun yes => ?_) _ _ state saved lock bytes ?_ ?_ ?_ ?_ ?_
        · obtain ⟨y, only', null⟩ := (coinbase_slots tx).mp yes
          rw [only] at only'
          cases only'
          exact zero ((null_parts _).mp null).2
        all_goals simp only [↓readPut]
    · go_run 0xf6
      refine other (fun yes => ?_) _ _ state' saved' lock (fun _ _ _ _ => rfl) ?_ ?_ ?_ ?_ ?_
      · obtain ⟨y, only', null⟩ := (coinbase_slots tx).mp yes
        rw [only] at only'
        cases only'
        exact more (by rw [((null_parts _).mp null).1])
      all_goals simp only [↓readPut]
  · go_run 0xf6
    refine other (fun yes => ?_) _ _ state' saved' lock (fun _ _ _ _ => rfl) ?_ ?_ ?_ ?_ ?_
    · obtain ⟨x, only, -⟩ := (coinbase_slots tx).mp yes
      exact more (single.mpr (by rw [only]; rfl))
    all_goals simp only [↓readPut]

end BtcLean.Impl.ISA.RV64.Chain
