import BtcLean.Impl.ISA.X86.Chain.BtcdSequenceEach
import BtcLean.Impl.ISA.X86.Chain.BtcdTxCoinbase
import BtcLean.Impl.ISA.X86.Chain.Go.Compare

/-!
  # The body of btcd's calcSequenceLock on x86-64

  Checked claims:
  * `leads_lockBody`: after the question about the deployment, the function computes the lock of
    the transaction.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CoinMapView Given same_all)
open BtcLean.Impl.ISA.RV64.Chain (SequenceLockAt coinbase_slots null_parts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs ks : List (Word × Nat)} {cost depth k n i D : Nat} {p a : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {h : BlockHeader} {l : List BlockHeader}
  {claim : (Nat → Word) → Memory → Prop} {g₀ : Flags} {fs : Word}

/-- What the function keeps on its stack before the loop. -/
structure LockSaved (u : Nat → Word) (a : Word) (p : Word) (m : Memory) : Prop where
  /-- The block. -/
  node : readLE m (u 4 + 16#64) 8 = u 3
  /-- The transaction. -/
  tx : readLE m (u 4 + 24#64) 8 = u 1
  /-- The view. -/
  view : readLE m (u 4 + 32#64) 8 = u 7
  /-- The lock. -/
  lock : readLE m (u 4 + 18446744073709551512#64) 8 = a
  /-- The map of the view. -/
  map : readLE m (u 7) 8 = p

set_option maxRecDepth 65536 in
/-- The byte DL says whether the deployment is active. -/
theorem leads_lockBody (lib : CoinRuntime G V) (sort : SortLibrary G) (gl : SequenceInputs G S)
    (deep : G.deep + 72 ≤ depth)
    (cheap : tx.body.inputs.val.length * (3 * G.fee + 176) ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 40)] [(u 7, 8)] D cost) (big : 232 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 40))
    (obj : Owned (reads G.p) (writes G.p) 8 (a, 16))
    (off : Away (a, 16) [(u 4 + 18446744073709551384#64, 232), (u 4 + 8#64, 40), (u 4, 8),
      (u 7, 8)])
    (view : Shown (reads G.p) 8 (u 7, 8)) (node : ChainAt G.base S (u 3) (h :: l)) (some : l ≠ [])
    (one : bs[i]? = Option.some (u 1)) (two : txs[i]? = Option.some tx)
    (many : tx.body.inputs.val.length < 2 ^ 31) (pos : 0 < tx.body.inputs.val.length)
    (known : ¬tx.Coinbase → ∀ o ∈ tx.body.spends, (t.entry o).isSome ∧ t.heightAt o ≤ l.length)
    (low : l.length + 65536 ≤ 2 ^ 31) {on : Prop} [Decidable on] {q : Nat → Word} {g : Flags}
    {heap : Memory}
    (state : LockState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) a depth k p bs txs hs ks t n heap)
    (held : LockSaved u a p heap) (lock : SequenceLockAt heap a (-1, -1))
    (mid : Midway G 224 u start q heap)
    (at2 : (q 2).setWidth 8 = if on then 1#8 else 0#8) (at0 : q 0 = a)
    (finish : ∀ q last,
      LockState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) a depth 0 p bs txs hs ks t n last →
      SequenceLockAt last a (t.lockOf on l tx) → (∀ s ∈ hs ++ ks, Same s heap last) → q 0 = a →
      q 3 = 0#64 → claim q last) :
    Leads G.p G.lib ⟨0x7a72a4#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectSequenceBase, u, g₀, start, fs⟩ ws cost claim) := by
  have spends : tx.body.inputs.val = (slots tx).map (·.input) := (slots_inputs tx).symm
  have known' (no : ¬tx.Coinbase) : ∀ x ∈ slots tx, (t.entry x.input.prevout).isSome ∧
      t.heightAt x.input.prevout ≤ l.length := fun x mem => known no _ (by
    rw [TxBody.spends, spends, List.map_map]
    exact List.mem_map_of_mem (f := (·.prevout) ∘ (·.input)) mem)
  have none (no : tx.Coinbase ∨ ¬on ∨ tx.body.version.toNat < 2) (q : Nat → Word) (g : Flags)
      (heap' : Memory)
      (state : LockState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) a depth k p bs txs hs ks t n
        heap') (mid : Midway G 224 u start q heap') (lock : SequenceLockAt heap' a (-1, -1))
      (same : ∀ s ∈ hs ++ ks, Same s heap heap') (at0 : q 0 = a) :
      Leads G.p G.lib ⟨0x7a735e#64, q, g, heap', fs⟩
        (Returned G ⟨btcdAMD64ConnectSequenceBase, u, g₀, start, fs⟩ ws cost claim) := by
    have state' := state
    obtain ⟨⟨⟨-, connect⟩, -⟩, now, pool, coins⟩ := state
    delta lockWrites lockHolds at *
    have ready' := ready
    xgo_resume 224
    xgo_run
    xgo_return
    exact finish _ _ ⟨state'.code, state'.now.cheaper (Nat.zero_le _), pool, coins⟩
      (CoinTable.lockOf_off no ▸ lock) same (by simp only [↓readPut]) (by simp only [↓readPut])
  have box := state.coins.box one two
  have msg := box.msg
  have head : Shown (reads G.p) 8 _ := box.shown
  have head' := box.own
  have body : Shown (reads G.p) 8 _ := msg.shown
  have body' := msg.own
  have ins := msg.inputs
  have count := msg.ins.len
  have version := msg.version
  simp only [BitVec.add_assoc, addLiterals] at count
  have length : (slots tx).length = tx.body.inputs.val.length := by
    rw [← slots_inputs, List.length_map]
  have state' := state
  have held' := held
  have mid' := mid
  obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩, now, pool, coins⟩ := state
  obtain ⟨node_, tx_, view_, lock_, map⟩ := held
  delta lockWrites lockHolds at *
  have ready' := ready
  xgo_resume 224
  xgo_run
  have wide_ := tx.body.version.toNat_lt
  rw [show (BitVec.setWidth 32 (BitVec.ofNat 64 tx.body.version.toNat)).toNat =
    tx.body.version.toNat by rw [narrow_ofNat, toNat_small32 (by omega)]]
  refine leads_branch (fun older => ?_) fun new => ?_
  · exact none (.inr (.inr older)) _ _ heap state' (by xgo_midway) lock (fun _ _ _ _ => rfl)
      (by simp only [↓readPut])
  xgo_run
  by_cases yes : on
  swap
  · rw [ite_eq_right yes] at at2
    rw [ite_eq_left at2]
    exact none (.inr (.inl yes)) _ _ heap state' (by xgo_midway) lock (fun _ _ _ _ => rfl)
      (by simp only [↓readPut])
  rw [ite_eq_left yes] at at2
  rw [ite_eq_right (by rw [at2]; decide)]
  have first (coinbase : tx.Coinbase) (q : Nat → Word) (g : Flags) (heap' : Memory)
      (state : LockState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) a depth k p bs txs hs ks t n
        heap') (lock : SequenceLockAt heap' a (-1, -1)) (mid : Midway G 224 u start q heap')
      (same : ∀ s ∈ hs ++ ks, Same s heap heap') (at0 : q 0 = a) (at1 : q 1 = 1#64) :
      Leads G.p G.lib ⟨0x7a732d#64, q, g, heap', fs⟩
        (Returned G ⟨btcdAMD64ConnectSequenceBase, u, g₀, start, fs⟩ ws cost claim) := by
    have state' := state
    obtain ⟨⟨⟨-, connect⟩, -⟩, now, pool, coins⟩ := state
    clear back saved
    have ready' := ready'
    xgo_resume 224
    xgo_run 350
    exact none (.inl coinbase) _ _ heap' state' (by xgo_midway) lock same at0
  have other (no : ¬tx.Coinbase) (q : Nat → Word) (g : Flags) (heap' : Memory)
      (state : LockState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) a depth k p bs txs hs ks t n
        heap') (held : LockSaved u a p heap') (lock : SequenceLockAt heap' a (-1, -1))
      (mid : Midway G 224 u start q heap') (same : ∀ s ∈ hs ++ ks, Same s heap heap')
      (at0 : q 0 = a) (at1 : q 1 = 0#64) (at7 : q 7 = S.data (u 1)) :
      Leads G.p G.lib ⟨0x7a732d#64, q, g, heap', fs⟩
        (Returned G ⟨btcdAMD64ConnectSequenceBase, u, g₀, start, fs⟩ ws cost claim) := by
    obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩, now, pool, coins⟩ := state
    obtain ⟨node_, tx_, view_, lock_, map⟩ := held
    obtain ⟨time_, height_⟩ := lock
    have low' := node.1.low
    have own' := node.1.own
    have shown' : Shown (reads G.p) 8 (u 3, 120) := node.1.shown
    have at_ := node.1.height
    clear back saved
    delta lockWrites lockHolds at *
    have ready' := ready'
    xgo_resume 224
    xgo_run 416
    have up : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 l.length) + 1#32) =
        BitVec.ofNat 64 (l.length + 1) := by
      rw [narrow_ofNat, ← wide_small (show l.length + 1 < 2 ^ 32 by omega), BitVec.ofNat_add]
    refine leads_name (fun mid => SequenceCode G mid ∧
      Changes [(u 4 + 18446744073709551384#64, 232)] heap' mid ∧
      LockKept u a p (S.data (S.data (u 1) + 8#64)) (slots tx).length (l.length + 1) mid ∧
      SequenceLockAt mid a (-1, -1) ∧ readLE mid (u 4) 8 = readLE start (u 4) 8 ∧
      readLE mid (u 4 + 18446744073709551608#64) 8 = u 5)
      ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩, by region,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?upper, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ ?onward
    case upper =>
      simp only [readMemory]
      rw [up, BitVec.ushiftRight_zero, narrow_ofNat, wide_small (by omega)]
    case onward =>
      clear sigs scripts merkle sizes code connect header node_ tx_ view_ lock_ map time_ height_
      intro mid ⟨code, stores, kept, lock, back, saved⟩
      have one' := pool.same (w := [(u 4 + 18446744073709551384#64, 232)]) (by region) stores
      obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
      replace coins := coins.same lib.maps fun s mem => one' s (List.mem_append_left _ mem)
      refine leads_lockEach (xs := slots tx) (d := S.data (S.data (u 1) + 8#64)) lib sort gl deep
        ready' big args obj off view node some ins (by rw [length]; exact many)
        (fun x mem => (known' no x mem).1) (fun x mem => (known' no x mem).2) low (slots tx).length
        0 k (-1, -1) _ _ mid (Nat.zero_add _) (by rw [length]; exact cheap) ⟨code, now, pool, coins⟩
        kept lock ?mid (by decide) (by decide) ⟨?_, ?_, ?_, ?_⟩
        fun q g last state kept lock mid same' at0 => ?done
      case mid => xgo_midway
      case done =>
        rw [List.drop_zero, ← spends, ← CoinTable.lockOf_on yes (Nat.le_of_not_lt new) no] at lock
        have state' := state
        obtain ⟨⟨⟨-, connect⟩, -⟩, now, pool, coins⟩ := state
        clear back saved
        delta lockWrites lockHolds at *
        have ready := ready'
        xgo_resume 224
        xgo_run
        xgo_return
        exact finish _ _ state' lock (same_all same (same_all one' same'))
          (by simp only [↓readPut]) (by simp only [↓readPut])
      all_goals simp only [↓readPut]
    all_goals simp only [readMemory]
    exact height_
  have pos' : 0 < (slots tx).length := by omega
  xgo_run
  refine leads_branch (fun one' => ?_) fun more => ?_
  · have only_ : (slots tx).length = 1 := by
      have := congrArg BitVec.toNat one'
      simp only [BitVec.toNat_ofNat] at this
      omega
    obtain ⟨x, only⟩ := List.length_eq_one_iff.mp only_
    have rows := ins
    rw [only] at rows
    obtain ⟨shown', inside, input, -⟩ := rows
    replace shown' : Shown (reads G.p) 8 _ := shown'
    have vout := input.index
    have len_ : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
    have shownx : Shown (reads G.p) 8 _ := input.shown
    have ownx := input.own
    have wide := x.input.prevout.vout.toNat_lt
    have index : BitVec.setWidth 32 (BitVec.ofNat 64 x.input.prevout.vout.toNat) =
        4294967295#32 ↔ BitVec.ofNat 64 x.input.prevout.vout.toNat = 4294967295#64 := by
      rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, BitVec.toNat_setWidth]
      simp only [BitVec.toNat_ofNat]
      omega
    xgo_run
    refine leads_branch (fun last => ?_) fun more => ?_
    · rw [index] at last
      xgo_run
      xgo_keep pool lib.blocks.texts x.input.prevout.txid.bytes (List.replicate 32 0)
        with q heap' eq
      · rw [len_]
      · exact input.hash
      · exact gl.coins.gl.zeroHash
      · rw [len_, List.length_replicate]
      obtain ⟨time_, height_⟩ := lock
      have state : LockState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) a depth k p bs txs hs ks t n
          heap' :=
        ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩, now, pool,
          coins.same lib.maps fun s mem => bytes s (List.mem_append_left _ mem)⟩
      have held : LockSaved u a p heap' := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
      have lock : SequenceLockAt heap' a (-1, -1) := by
        refine ⟨?_, ?_⟩ <;> simp only [readMemory]
        exact height_
      xgo_run
      by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
      · rw [ite_eq_left zero] at eq
        rw [ite_eq_left (by rw [flip_byte, eq]; decide)]
        xgo_run 301
        exact first ((coinbase_slots tx).mpr ⟨x, only, (null_parts _).mpr ⟨last, zero⟩⟩) _ _ _
          state lock (by xgo_midway) bytes (by simp only [↓readPut]) (by simp only [↓readPut])
      · rw [ite_eq_right zero] at eq
        rw [ite_eq_right (by rw [flip_byte, eq]; decide)]
        xgo_run 301
        refine other (fun yes => ?_) _ _ _ state held lock (by xgo_midway) bytes ?_ ?_ ?_
        · obtain ⟨y, only', null⟩ := (coinbase_slots tx).mp yes
          rw [only] at only'
          cases only'
          exact zero ((null_parts _).mp null).2
        all_goals simp only [↓readPut]
    · rw [index] at more
      xgo_run 301
      refine other (fun yes => ?_) _ _ _ state' held' lock (by xgo_midway) (fun _ _ _ _ => rfl)
        ?_ ?_ ?_
      · obtain ⟨y, only', null⟩ := (coinbase_slots tx).mp yes
        rw [only] at only'
        cases only'
        exact more (by rw [((null_parts _).mp null).1])
      all_goals simp only [↓readPut]
  · xgo_run 301
    refine other (fun yes => ?_) _ _ _ state' held' lock (by xgo_midway) (fun _ _ _ _ => rfl)
      ?_ ?_ ?_
    · obtain ⟨x, only, -⟩ := (coinbase_slots tx).mp yes
      exact more (by rw [only]; rfl)
    all_goals simp only [↓readPut]

end BtcLean.Impl.ISA.X86.Chain
