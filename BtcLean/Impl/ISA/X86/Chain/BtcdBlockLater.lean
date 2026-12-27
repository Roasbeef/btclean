import BtcLean.Impl.ISA.X86.Chain.BtcdBlockFirst

/-!
  # The later transactions in btcd's checkBlockSanity on x86-64

  Checked claims:
  * `leads_sanityLater`: the loop over the other transactions rejects a block
    with a second coinbase.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Pointers BoxAt count_le count_lt)
open BtcLean.Impl.ISA.RV64.Chain (null_parts coinbase_slots)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)} {e : Nat}
  {r : Nat → Word} {m : Memory} {a d fs : Word} {f : Flags}

set_option maxRecDepth 65536 in
/-- The loop has the index `i`, and the transactions `xs` are left. The function
goes on at `0x7c2e2d` if one of them is a coinbase and otherwise at `0x7c2eba`. -/
theorem leads_sanityLater {post : State → Prop} (lib : BlockLibrary G)
    (gl : Globals G S) (room : SanityRoom G c) {n : Nat} (small : n < 2 ^ 62) (xs : List Tx)
    {i : Nat} (left : i + xs.length = n) (st : SanityState G S c more e r m)
    (slots_ : SanitySlots c a m)
    (saved_n : readLE m (c.u 4 + 18446744073709551168#64) 8 = BitVec.ofNat 64 n)
    (saved_d : readLE m (c.u 4 + 18446744073709551552#64) 8 = d)
    (items : Pointers G.base S (BoxAt G.base S) (d + BitVec.ofNat 64 i <<< 3) xs)
    (at2 : r 2 = d) (at6 : r 6 = BitVec.ofNat 64 n) (at1 : r 1 = BitVec.ofNat 64 i) (at0 : r 0 = a)
    (at3 : r 3 = BitVec.ofNat 64 c.txs.length)
    (bad : (¬∀ tx ∈ xs, ¬tx.Coinbase) → ∀ q g heap, SanityState G S c more e q heap →
      Leads G.p G.lib ⟨0x7c2e2d#64, q, g, heap, fs⟩ post)
    (good : (∀ tx ∈ xs, ¬tx.Coinbase) → ∀ q g heap, SanityState G S c more e q heap →
      SanitySlots c a heap → q 0 = a → q 3 = BitVec.ofNat 64 c.txs.length →
      Leads G.p G.lib ⟨0x7c2eba#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c2da6#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f m i with
  | nil =>
    have st' := st
    sanity_open room st
    simp only [List.length_nil, Nat.add_zero] at left
    subst left
    xgo_run
    rw [ite_eq_left le_rfl]
    exact good (by simp) r _ m st' slots_ at0 at3
  | cons tx xs ih =>
    rw [List.length_cons] at left
    obtain ⟨shown', inside, box, tail⟩ := rows_cons items
    have shown0 : Shown (reads G.p) 8 _ := box.shown
    have own0 := box.own
    have at_ := box.msg
    have shown : Shown (reads G.p) 8 _ := at_.shown
    have within := at_.own
    have len := at_.ins.len
    have lt := at_.ins.small
    have rows := at_.inputs
    simp only [BitVec.add_assoc, addLiterals] at len
    -- The step to the next transaction.
    have step (no : ¬tx.Coinbase) (q : Nat → Word) (g : Flags) (heap : Memory)
        (st : SanityState G S c more e q heap) (slots_ : SanitySlots c a heap)
        (saved_n : readLE heap (c.u 4 + 18446744073709551168#64) 8 = BitVec.ofNat 64 n)
        (saved_d : readLE heap (c.u 4 + 18446744073709551552#64) 8 = d) (at2 : q 2 = d)
        (at6 : q 6 = BitVec.ofNat 64 n) (at1 : q 1 = BitVec.ofNat 64 i) (at0 : q 0 = a)
        (at3 : q 3 = BitVec.ofNat 64 c.txs.length) :
        Leads G.p G.lib ⟨0x7c2da3#64, q, g, heap, fs⟩ post := by
      sanity_open room st
      xgo_run 838
      refine ih (i := i + 1) (by omega) (by xsanity_state) slots_ saved_n saved_d (rows_next tail)
        (by xtx_fact) (by xtx_fact) ?_ (by xtx_fact) (by xtx_fact)
        (fun h => bad fun all => h fun tx mem => all tx (.tail _ mem))
        (fun h => good (List.forall_mem_cons.mpr ⟨no, h⟩))
      simp only [↓readPut, at1, BitVec.ofNat_add]
    clear ih tail
    sanity_open room st
    obtain ⟨one_slot, two_slot⟩ := slots_
    obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
    dsimp only [SanityCall.A, SanitySlots] at *
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run
    refine leads_branch (fun one => ?_) fun two => ?_
    · obtain ⟨x, single⟩ := (single_slot lt).mp one
      rw [single] at rows
      obtain ⟨shownp, insidep, one, -⟩ := rows_cons rows
      have vout := one.index
      have bytes : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
      have shownx : Shown (reads G.p) 8 _ := one.shown
      have ownx := one.own
      xgo_run
      simp only [last_index]
      refine leads_branch (fun last => ?_) fun other => ?_
      · xgo_run
        xgo_boxes lib.texts x.input.prevout.txid.bytes (List.replicate 32 0) with q heap eq
        · rw [bytes]
        · exact one.hash
        · exact gl.zeroHash
        · rw [bytes, List.length_replicate]
        by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
        · rw [ite_eq_left zero] at eq
          xgo_run
          rw [ite_eq_left (by rw [flip_byte, eq]; decide)]
          xgo_run 973
          refine bad (fun all => all tx (.head _) ?_) _ _ _ (by xsanity_state)
          exact (coinbase_slots tx).mpr ⟨x, single, (null_parts _).mpr ⟨last, zero⟩⟩
        · rw [ite_eq_right zero] at eq
          xgo_run
          rw [ite_eq_right (by rw [flip_byte, eq]; decide)]
          xgo_run 835
          refine step ?_ _ _ _ (by xsanity_state) ⟨by xtx_fact, by xtx_fact⟩ (by xtx_fact)
            (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
          rw [coinbase_slots]
          rintro ⟨y, eq', null⟩
          obtain rfl := List.singleton_injective (single.symm.trans eq')
          exact zero ((null_parts _).mp null).2
      · xgo_run 835
        refine step ?_ _ _ _ (by xsanity_state) ⟨by xtx_fact, by xtx_fact⟩ (by xtx_fact)
          (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
        rw [coinbase_slots]
        rintro ⟨y, eq', null⟩
        obtain rfl := List.singleton_injective (single.symm.trans eq')
        exact other ((null_parts _).mp null).1
    · xgo_run 835
      refine step ?_ _ _ _ (by xsanity_state) ⟨by xtx_fact, by xtx_fact⟩ (by xtx_fact)
        (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
      rw [coinbase_slots]
      rintro ⟨y, eq', -⟩
      exact two ((single_slot lt).mpr ⟨y, eq'⟩)

end BtcLean.Impl.ISA.X86.Chain
