import BtcLean.Consensus.CheckTransaction
import BtcLean.Impl.ISA.RV64.Chain.Go.Compare
import BtcLean.Impl.ISA.RV64.Chain.Go.Globals
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt
import BtcLean.Impl.ISA.RV64.Chain.TxState

/-!
  # The empty references in btcd's transaction check on RV64

  Only a coinbase transaction may spend the null output. The last loop of
  CheckTransactionSanity looks for it in all other transactions.

  Checked claims:
  * `btcdNull_iff`: the null output has the largest index and a hash of zeros.
  * `leads_txNulls`: the loop leaves early exactly when an input spends it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

/-- The null output has the largest index and a hash of zeros. -/
theorem btcdNull_iff (o : OutPoint) : o = OutPoint.null ↔
    BitVec.ofNat 64 o.vout.toNat = 4294967295#64 ∧ o.txid.bytes = List.replicate 32 0 := by
  have hash : OutPoint.null.txid.bytes = List.replicate 32 0 := by decide
  have lt := o.vout.toNat_lt
  constructor
  · rintro rfl
    exact ⟨by decide, hash⟩
  · rintro ⟨index, bytes⟩
    have number := congrArg BitVec.toNat index
    simp only [BitVec.toNat_ofNat] at number
    rw [← hash] at bytes
    have number : o.vout = 0xffffffff := UInt32.toNat_inj.mp (by
      rw [show (0xffffffff : UInt32).toNat = 4294967295 from rfl]
      omega)
    cases o
    exact OutPoint.mk.injEq .. ▸ ⟨Subtype.ext bytes, number⟩

set_option maxRecDepth 65536 in
/-- The loop over the inputs. The function goes on at `0x2f4204` when an input
spends the null output and otherwise at `0x2f41ae`. -/
theorem leads_txNulls {post : Btcd.RiscV.State → Prop} {A : Activation} {sp tx self back : Word}
    {e : Nat} (lib : BlockLibrary G) (gl : Globals G S)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 584))
    {n : Nat} (small : n < 2 ^ 63) (xs : List SegwitInput)
    (st : TxState G S A sp tx self back e r m) {i : Nat} (count : i + xs.length = n)
    (len : r 5 = BitVec.ofNat 64 n) (index : r 7 = BitVec.ofNat 64 i)
    (rows : Pointers G S (InputAt G S) (r 6) xs)
    (size : readLE m (sp + 56#64) 8 = BitVec.ofNat 64 n)
    (bad : ¬(∀ x ∈ xs, x.input.prevout ≠ OutPoint.null) → ∀ q heap,
      TxState G S A sp tx self back e q heap → Leads G.p G.lib ⟨0x2f4204#64, q, heap⟩ post)
    (good : (∀ x ∈ xs, x.input.prevout ≠ OutPoint.null) → ∀ q heap,
      TxState G S A sp tx self back e q heap → Leads G.p G.lib ⟨0x2f41ae#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f41c4#64, r, m⟩ post := by
  induction xs generalizing r m i with
  | nil =>
    obtain ⟨now, jumps, code, top, thread, link, own, arg⟩ := st
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact good (by simp) r m ⟨now, jumps, code, top, thread, link, own, arg⟩
  | cons x xs ih =>
    obtain ⟨now, jumps, code, top, thread, link, own, arg⟩ := st
    obtain ⟨shown, inside, one, rest⟩ := rows
    have shown' := one.shown
    have own' := one.own
    have still := now.world.still
    have skirts := now.skirts
    have vout := one.index
    have bytes : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
    rw [List.length_cons] at count
    rw [List.forall_mem_cons] at bad good
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    have mask : 18446744073709551615#64 >>> 32 = 4294967295#64 := by decide
    rw [mask]
    refine leads_branch (fun last => ?_) fun other => ?_
    · go_run
      go_call lib.texts x.input.prevout.txid.bytes (List.replicate 32 0) with q heap eq
      · rw [bytes]
      · exact one.hash
      · exact gl.zeroHash
      · rw [bytes, List.length_replicate]
      by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
      · rw [ite_eq_left zero] at eq
        go_run 1476
        exact bad (fun all => all.1 ((btcdNull_iff _).mpr ⟨last, zero⟩)) _ _ (by tx_state)
      · rw [ite_eq_right zero] at eq
        go_run 1412
        have fine : x.input.prevout ≠ OutPoint.null := fun h => zero ((btcdNull_iff _).mp h).2
        exact ih (i := i + 1) (by tx_state) (by omega) (by tx_fact) (by tx_fact)
          (by simpa only [↓readPut, readKnown] using rest) (by tx_fact)
          (fun h => bad fun all => h all.2) fun h => good ⟨fine, h⟩
    · go_run 1412
      have fine : x.input.prevout ≠ OutPoint.null := fun h => other ((btcdNull_iff _).mp h).1
      exact ih (i := i + 1) (by tx_state) (by omega) (by tx_fact) (by tx_fact)
        (by simpa only [↓readPut, readKnown] using rest) (by tx_fact)
        (fun h => bad fun all => h all.2) fun h => good ⟨fine, h⟩

end BtcLean.Impl.ISA.RV64.Chain
