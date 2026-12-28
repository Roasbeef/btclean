import BtcLean.Impl.ISA.RV64.Chain.BtcdTxNulls
import BtcLean.Impl.ISA.X86.Chain.Go.Compare
import BtcLean.Impl.ISA.X86.Chain.Go.Globals
import BtcLean.Impl.ISA.X86.Chain.Go.Indexed
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # The empty references in btcd's transaction check on x86-64

  Only a coinbase transaction may spend the null output. The last loop of
  CheckTransactionSanity looks for it in all other transactions.

  Checked claims:
  * `leads_txNulls`: the loop leaves early exactly when an input spends it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Pointers InputAt count_le)
open BtcLean.Impl.ISA.RV64.Chain (null_parts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r r₀ : Nat → Word} {m m₀ : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop over the inputs. The function goes on at `0x7c9555` when an input
spends the null output and otherwise at `0x7c94ef`. -/
theorem leads_txNulls {post : State → Prop} {tx d : Word} {e cost : Nat} (lib : BlockLibrary G)
    (gl : Globals G S) (ready : Ready G S r₀ m₀ [(r₀ 4 + 8#64, 8)] [] (G.deep + 592) cost)
    {n : Nat} (small : n < 2 ^ 63) (xs : List SegwitInput)
    (st : TxState G S r₀ m₀ cost tx e r m) {i : Nat} (count : i + xs.length = n)
    (len : r 6 = BitVec.ofNat 64 n) (index : r 0 = BitVec.ofNat 64 i) (base : r 2 = d)
    (rows : Pointers G.base S (InputAt G.base S) (d + BitVec.ofNat 64 i <<< 3) xs)
    (size : readLE m (r₀ 4 + 18446744073709551408#64) 8 = BitVec.ofNat 64 n)
    (array : readLE m (r₀ 4 + 18446744073709551600#64) 8 = d)
    (bad : ¬(∀ x ∈ xs, x.input.prevout ≠ OutPoint.null) → ∀ q g heap,
      TxState G S r₀ m₀ cost tx e q heap → Leads G.p G.lib ⟨0x7c9555#64, q, g, heap, fs⟩ post)
    (good : (∀ x ∈ xs, x.input.prevout ≠ OutPoint.null) → ∀ q g heap,
      TxState G S r₀ m₀ cost tx e q heap → Leads G.p G.lib ⟨0x7c94ef#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c9508#64, r, f, m, fs⟩ post := by
  induction xs generalizing r f m i with
  | nil =>
    obtain ⟨now, code, mid, own, arg⟩ := st
    xgo_resume 584
    xgo_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact good (by simp) r _ m ⟨now, code, mid, own, arg⟩
  | cons x xs ih =>
    obtain ⟨now, code, mid, own, arg⟩ := st
    obtain ⟨shown, inside, one, rest⟩ := rows_cons rows
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    have vout := one.index
    have bytes : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
    rw [List.length_cons] at count
    rw [List.forall_mem_cons] at bad good
    xgo_resume 584
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run
    have same : BitVec.setWidth 32 (BitVec.ofNat 64 x.input.prevout.vout.toNat) = 4294967295#32 ↔
        BitVec.ofNat 64 x.input.prevout.vout.toNat = 4294967295#64 := by
      have lt := x.input.prevout.vout.toNat_lt
      simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    simp only [same]
    refine leads_branch (fun last => ?_) fun other => ?_
    · xgo_run
      xgo_call lib.texts x.input.prevout.txid.bytes (List.replicate 32 0) with q heap eq
      · rw [bytes]
      · exact one.hash
      · exact gl.zeroHash
      · rw [bytes, List.length_replicate]
      by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
      · rw [ite_eq_left zero] at eq
        xgo_run
        rw [ite_eq_right (by rw [low_byte, eq]; decide)]
        exact bad (fun all => all.1 ((null_parts _).mpr ⟨last, zero⟩)) _ _ _ (by xtx_state)
      · rw [ite_eq_right zero] at eq
        xgo_run
        rw [ite_eq_left (by rw [low_byte, eq])]
        xgo_run 1864
        have fine : x.input.prevout ≠ OutPoint.null := fun h => zero ((null_parts _).mp h).2
        exact ih (i := i + 1) (by xtx_state) (by omega) (by xtx_fact) (by xtx_fact) (by xtx_fact)
          (rows_next rest) (by xtx_fact) (by xtx_fact)
          (fun h => bad fun all => h all.2) fun h => good ⟨fine, h⟩
    · xgo_run 1864
      have fine : x.input.prevout ≠ OutPoint.null := fun h => other ((null_parts _).mp h).1
      exact ih (i := i + 1) (by xtx_state) (by omega) (by xtx_fact) (by xtx_fact) (by xtx_fact)
        (rows_next rest) (by xtx_fact) (by xtx_fact)
        (fun h => bad fun all => h all.2) fun h => good ⟨fine, h⟩

end BtcLean.Impl.ISA.X86.Chain
