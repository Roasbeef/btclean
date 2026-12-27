import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockFirst

/-!
  # The later transactions in btcd's checkBlockSanity on RV64

  Checked claims:
  * `leads_sanityLater`: the function rejects a block with a second coinbase, and
    otherwise goes on at the loop over all transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)} {e : Nat}
  {r : Nat → Word} {m : Memory} {a : Word}

set_option maxRecDepth 65536 in
/-- The loop has the index `i`, and the transactions `xs` are left. The function
goes on at `0x2f4c7c` if one of them is a coinbase and otherwise at `0x2f4cd6`. -/
theorem leads_sanityLater {post : Btcd.RiscV.State → Prop} (lib : BlockLibrary G)
    (gl : Globals G S) (room : SanityRoom G c) {n : Nat} (small : n < 2 ^ 62) (xs : List Tx)
    {i : Nat} (left : i + xs.length = n) (st : SanityState G S c more e r m)
    (slots_ : SanitySlots c a m) (saved : readLE m (c.sp + 136#64) 8 = BitVec.ofNat 64 n)
    (items : Pointers G S (BoxAt G S) (r 5) xs)
    (at6 : r 6 = BitVec.ofNat 64 n) (at7 : r 7 = BitVec.ofNat 64 i) (at10 : r 10 = a)
    (at11 : r 11 = BitVec.ofNat 64 c.txs.length)
    (bad : (¬∀ tx ∈ xs, ¬tx.Coinbase) → ∀ q heap, SanityState G S c more e q heap →
      Leads G.p G.lib ⟨0x2f4c7c#64, q, heap⟩ post)
    (good : (∀ tx ∈ xs, ¬tx.Coinbase) → ∀ q heap, SanityState G S c more e q heap →
      SanitySlots c a heap → q 10 = a → q 11 = BitVec.ofNat 64 c.txs.length →
      Leads G.p G.lib ⟨0x2f4cd6#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f4c0c#64, r, m⟩ post := by
  induction xs generalizing r m i with
  | nil =>
    obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread,
      back, self, msg⟩ := st
    simp only [List.length_nil, Nat.add_zero] at left
    subst left
    go_run
    rw [ite_eq_left le_rfl]
    exact good (by simp) r m (by sanity_state) slots_ at10 at11
  | cons tx xs ih =>
    rw [List.length_cons] at left
    obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread,
      back, self, msg⟩ := st
    obtain ⟨one_slot, two_slot⟩ := slots_
    obtain ⟨shown', inside, box, tail⟩ := items
    have frame := room.frame
    have still := now.world.still
    have skirts := now.skirts
    have shown0 := box.shown
    have own0 := box.own
    have at_ := box.msg
    have shown := at_.shown
    have within := at_.own
    have len := at_.ins.len
    have lt := at_.ins.small
    have rows := at_.inputs
    simp only [BitVec.add_assoc, addLiterals] at len
    -- The step to the next transaction.
    have step (no : ¬tx.Coinbase) (q : Nat → Word) (heap : Memory)
        (st : SanityState G S c more e q heap) (slots_ : SanitySlots c a heap)
        (saved : readLE heap (c.sp + 136#64) 8 = BitVec.ofNat 64 n) (at5 : q 5 = r 5)
        (at6 : q 6 = BitVec.ofNat 64 n) (at7 : q 7 = BitVec.ofNat 64 i) (at10 : q 10 = a)
        (at11 : q 11 = BitVec.ofNat 64 c.txs.length) :
        Leads G.p G.lib ⟨0x2f4c08#64, q, heap⟩ post := by
      have code := st.code.sanity
      have top := st.top
      have thread := st.thread
      go_run 628
      refine ih (i := i + 1) (by omega) ⟨st.now, st.boxes, st.code, by tx_fact, by tx_fact,
        st.link, st.self,
        st.msg⟩ slots_ saved ?_ (by tx_fact) ?_ (by tx_fact) (by tx_fact)
        (fun h => bad fun all => h fun tx mem => all tx (.tail _ mem))
        (fun h => good (List.forall_mem_cons.mpr ⟨no, h⟩))
      · simpa only [↓readPut] using tail
      · simp only [↓readPut, BitVec.ofNat_add]
    clear ih tail
    generalize ptr : r 5 = d at *
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    refine leads_branch (fun one => ?_) fun two => ?_
    · obtain ⟨x, single⟩ := (single_slot lt).mp one
      rw [single] at rows
      obtain ⟨shownp, insidep, one, -⟩ := rows
      have vout := one.index
      have bytes : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
      have shownx := one.shown
      have ownx := one.own
      have mask : 18446744073709551615#64 >>> 32 = 4294967295#64 := by decide
      go_run
      rw [mask]
      refine leads_branch (fun last => ?_) fun other => ?_
      · go_run
        go_boxes lib.texts x.input.prevout.txid.bytes (List.replicate 32 0) with q heap eq
        · rw [bytes]
        · exact one.hash
        · exact gl.zeroHash
        · rw [bytes, List.length_replicate]
        by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
        · rw [ite_eq_left zero] at eq
          go_run 740
          refine bad (fun all => all tx (.head _) ?_) _ _ (by sanity_state)
          exact (btcdCoinbase_iff tx).mpr ⟨x, single, (btcdNull_iff _).mpr ⟨last, zero⟩⟩
        · rw [ite_eq_right zero] at eq
          go_run 624
          refine step ?_ _ _ (by sanity_state) ⟨by tx_fact, by tx_fact⟩ (by tx_fact) (by tx_fact)
            (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
          rw [btcdCoinbase_iff]
          rintro ⟨y, eq', null⟩
          obtain rfl := List.singleton_injective (single.symm.trans eq')
          exact zero ((btcdNull_iff _).mp null).2
      · go_run 624
        refine step ?_ _ _ (by sanity_state) ⟨by tx_fact, by tx_fact⟩ (by tx_fact) (by tx_fact)
          (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
        rw [btcdCoinbase_iff]
        rintro ⟨y, eq', null⟩
        obtain rfl := List.singleton_injective (single.symm.trans eq')
        exact other ((btcdNull_iff _).mp null).1
    · go_run 624
      refine step ?_ _ _ (by sanity_state) ⟨by tx_fact, by tx_fact⟩ (by tx_fact) (by tx_fact)
        (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
      rw [btcdCoinbase_iff]
      rintro ⟨y, eq', -⟩
      exact two ((single_slot lt).mpr ⟨y, eq'⟩)

end BtcLean.Impl.ISA.RV64.Chain
