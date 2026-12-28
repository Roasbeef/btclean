import BtcLean.Impl.ISA.RV64.Chain.BtcdTxCoinbase
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxAt
import BtcLean.Impl.ISA.RV64.Chain.StoreAt
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockErrors
import BtcLean.Impl.ISA.X86.Chain.Go.Compare
import BtcLean.Impl.ISA.X86.Chain.Go.Indexed
import BtcLean.Impl.ISA.X86.Chain.Go.SliceMask

/-!
  # The first transaction in btcd's checkBlockSanity on x86-64

  Checked claims:
  * `leads_sanityFirst`: the function rejects a block whose first transaction is
    not a coinbase, and goes on at the loop over the other transactions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Pointers BoxAt)
open BtcLean.Impl.ISA.RV64.Chain (null_parts coinbase_slots length_pred)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The frame has the slice of the structures btcutil.Tx, which starts at `a`. -/
def SanitySlots (c : SanityCall) (a : Word) (heap : Memory) : Prop :=
  readLE heap (c.u 4 + 18446744073709551456#64) 8 = a ∧
    readLE heap (c.u 4 + 18446744073709551136#64) 8 = BitVec.ofNat 64 c.txs.length

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)} {e cap : Nat}
  {r : Nat → Word} {m : Memory} {a fs : Word} {f : Flags}

/-- The code tests in this way whether there is one input. -/
theorem single_slot {xs : List SegwitInput} (small : xs.length < 2 ^ 63) :
    BitVec.ofNat 64 xs.length = 1#64 ↔ ∃ x, xs = [x] := by
  rw [← List.length_eq_one_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The code compares the index of the output as a word of 32 bits. -/
theorem last_index (v : UInt32) : BitVec.setWidth 32 (BitVec.ofNat 64 v.toNat) = 4294967295#32 ↔
    BitVec.ofNat 64 v.toNat = 4294967295#64 := by
  have lt := v.toNat_lt
  simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The function goes on at `0x7ca2e6` if the first transaction is a coinbase and
otherwise at `0x7ca0e8`. -/
theorem leads_sanityFirst {post : State → Prop} (lib : BlockLibrary G)
    (gl : Globals G S) (room : SanityRoom G c) {tx : Tx} {rest : List Tx}
    (txs_ : c.txs = tx :: rest) (items : Pointers G.base S (BoxAt G.base S) a c.txs)
    (few : c.txs.length ≤ cap) (small : cap < 2 ^ 63) (st : SanityState G S c more e r m)
    (at0 : r 0 = a) (at3 : r 3 = BitVec.ofNat 64 c.txs.length)
    (at1 : r 1 = BitVec.ofNat 64 cap)
    (yes : tx.Coinbase → ∀ q g heap, SanityState G S c more e q heap → SanitySlots c a heap →
      readLE heap (c.u 4 + 18446744073709551168#64) 8 = BitVec.ofNat 64 rest.length →
      readLE heap (c.u 4 + 18446744073709551552#64) 8 = q 2 → q 0 = a →
      q 3 = BitVec.ofNat 64 c.txs.length → q 6 = BitVec.ofNat 64 rest.length →
      (rest ≠ [] → q 2 = a + 8#64) → q 1 = BitVec.ofNat 64 0 →
      Leads G.p G.lib ⟨0x7ca2e6#64, q, g, heap, fs⟩ post)
    (no : ¬tx.Coinbase → ∀ q g heap, SanityState G S c more e q heap →
      Leads G.p G.lib ⟨0x7ca0e8#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7ca039#64, r, f, m, fs⟩ post := by
  sanity_open room st
  have rows := items
  rw [txs_] at rows
  obtain ⟨shown', inside, box, -⟩ := rows_cons rows
  have shown0 : Shown (reads G.p) 8 _ := box.shown
  have own0 := box.own
  have at_ := box.msg
  have shown : Shown (reads G.p) 8 _ := at_.shown
  have within := at_.own
  have len := at_.ins.len
  have lt := at_.ins.small
  have rows := at_.inputs
  simp only [BitVec.add_assoc, addLiterals] at len
  have count : c.txs.length = rest.length + 1 := by rw [txs_, List.length_cons]
  have some : BitVec.ofNat 64 c.txs.length ≠ 0#64 := by
    rw [Ne, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [coinbase_slots] at yes no
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A, SanitySlots] at *
  xgo_run
  rw [ite_eq_right some]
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
        xgo_run 838
        refine yes ⟨x, single, (null_parts _).mpr ⟨last, zero⟩⟩ _ _ _ (by xsanity_state)
          ⟨by xtx_fact, by xtx_fact⟩ ?_ ?_ (by xtx_fact) (by xtx_fact) ?_ ?_ (by xtx_fact)
        · simp only [readMemory]
          rw [count, length_pred]
        · simp only [↓readPut, readMemory]
        · simp only [↓readPut]
          rw [count, length_pred]
        · intro some
          simp only [↓readPut]
          have two : rest.length ≠ 0 := by simpa using some
          obtain ⟨j, rfl⟩ : ∃ j, cap = j + 1 := ⟨cap - 1, by omega⟩
          rw [length_pred, mask_eight (by omega) (by omega), BitVec.add_comm]
      · rw [ite_eq_right zero] at eq
        xgo_run
        rw [ite_eq_right (by rw [flip_byte, eq]; decide)]
        xgo_run 328
        refine no ?_ _ _ _ (by xsanity_state)
        rintro ⟨y, eq', null⟩
        obtain rfl := List.singleton_injective (single.symm.trans eq')
        exact zero ((null_parts _).mp null).2
    · xgo_run 328
      refine no ?_ _ _ _ (by xsanity_state)
      rintro ⟨y, eq', null⟩
      obtain rfl := List.singleton_injective (single.symm.trans eq')
      exact other ((null_parts _).mp null).1
  · xgo_run 328
    refine no ?_ _ _ _ (by xsanity_state)
    rintro ⟨y, eq', -⟩
    exact two ((single_slot lt).mpr ⟨y, eq'⟩)

end BtcLean.Impl.ISA.X86.Chain
