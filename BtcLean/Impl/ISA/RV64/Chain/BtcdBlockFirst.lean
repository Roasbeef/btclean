import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxCoinbase
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.SliceStep
import BtcLean.Impl.ISA.RV64.Chain.StoreAt

/-!
  # The first transaction in btcd's checkBlockSanity on RV64

  Checked claims:
  * `leads_sanityFirst`: the function rejects a block whose first transaction is
    not a coinbase, and goes on at the loop over the other transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The frame has the slice of the structures btcutil.Tx, which starts at `a`. -/
def SanitySlots (c : SanityCall) (a : Word) (heap : Memory) : Prop :=
  readLE heap (c.sp + 424#64) 8 = a ∧
    readLE heap (c.sp + 104#64) 8 = BitVec.ofNat 64 c.txs.length

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)} {e cap : Nat}
  {r : Nat → Word} {m : Memory} {a : Word}

/-- The code tests in this way whether there is one input. -/
theorem single_slot {xs : List SegwitInput} (small : xs.length < 2 ^ 63) :
    BitVec.ofNat 64 xs.length + 18446744073709551615#64 = 0#64 ↔ ∃ x, xs = [x] := by
  rw [← List.length_eq_one_iff, ← BitVec.toNat_inj, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The function goes on at `0x2f4c0c` if the first transaction is a coinbase and
otherwise at `0x2f4aa8`. -/
theorem leads_sanityFirst {post : Btcd.RiscV.State → Prop} (lib : BlockLibrary G)
    (gl : Globals G S) (room : SanityRoom G c) {tx : Tx} {rest : List Tx}
    (txs : c.txs = tx :: rest) (items : Pointers G S (BoxAt G S) a c.txs)
    (few : c.txs.length ≤ cap) (small : cap < 2 ^ 63) (st : SanityState G S c more e r m)
    (at10 : r 10 = a) (at11 : r 11 = BitVec.ofNat 64 c.txs.length)
    (at12 : r 12 = BitVec.ofNat 64 cap)
    (yes : tx.Coinbase → ∀ q heap, SanityState G S c more e q heap → SanitySlots c a heap →
      readLE heap (c.sp + 136#64) 8 = BitVec.ofNat 64 rest.length → q 10 = a →
      q 11 = BitVec.ofNat 64 c.txs.length → q 6 = BitVec.ofNat 64 rest.length →
      (rest ≠ [] → q 5 = a + 8#64) → q 7 = BitVec.ofNat 64 0 →
      Leads G.p G.lib ⟨0x2f4c0c#64, q, heap⟩ post)
    (no : ¬tx.Coinbase → ∀ q heap, SanityState G S c more e q heap →
      Leads G.p G.lib ⟨0x2f4aa8#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f4a18#64, r, m⟩ post := by
  obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread, back,
    self, msg⟩ := st
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have rows := items
  rw [txs] at rows
  obtain ⟨shown', inside, box, -⟩ := rows
  have shown0 := box.shown
  have own0 := box.own
  have at_ := box.msg
  have shown := at_.shown
  have within := at_.own
  have len := at_.ins.len
  have lt := at_.ins.small
  have rows := at_.inputs
  simp only [BitVec.add_assoc, addLiterals] at len
  have count : c.txs.length = rest.length + 1 := by rw [txs, List.length_cons]
  have some : BitVec.ofNat 64 c.txs.length ≠ 0#64 := by
    rw [Ne, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [btcdCoinbase_iff] at yes no
  go_run
  rw [ite_eq_right some]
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
        go_run 628
        refine yes ⟨x, single, (btcdNull_iff _).mpr ⟨last.symm, zero⟩⟩ _ _ (by sanity_state)
          ⟨by tx_fact, by tx_fact⟩ ?_ (by tx_fact) (by tx_fact) ?_ ?_ (by tx_fact)
        · simp only [readMemory]
          rw [count, length_pred]
        · simp only [↓readPut]
          rw [count, length_pred]
        · intro some
          simp only [↓readPut]
          have two : rest.length ≠ 0 := by simpa using some
          obtain ⟨j, rfl⟩ : ∃ j, cap = j + 1 := ⟨cap - 1, by omega⟩
          rw [length_pred, ones_negative (by omega) (by omega), BitVec.allOnes_and, BitVec.add_comm]
      · rw [ite_eq_right zero] at eq
        go_run 272
        refine no ?_ _ _ (by sanity_state)
        rintro ⟨y, eq', null⟩
        obtain rfl := List.singleton_injective (single.symm.trans eq')
        exact zero ((btcdNull_iff _).mp null).2
    · go_run 272
      refine no ?_ _ _ (by sanity_state)
      rintro ⟨y, eq', null⟩
      obtain rfl := List.singleton_injective (single.symm.trans eq')
      exact other ((btcdNull_iff _).mp null).1.symm
  · go_run 272
    refine no ?_ _ _ (by sanity_state)
    rintro ⟨y, eq', -⟩
    exact two ((single_slot lt).mpr ⟨y, eq'⟩)

end BtcLean.Impl.ISA.RV64.Chain
