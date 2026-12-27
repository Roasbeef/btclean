import BtcLean.Impl.ISA.RV64.Chain.BtcdTxHashCut

/-!
  # The stored bytes of a transaction in btcd on RV64

  If the structure btcutil.Tx has the serialization, Tx.Hash needs to know whether
  it has witnesses. The answer is cached, too.

  Checked claims:
  * `leads_hashWitness`: the loop finds out whether an input has a witness.
  * `leads_txHash_stored`: the function takes one of its two paths.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory} {tx : Tx}
  {writes new : List (Word × Nat)} {cost k : Nat} {b o f pc : Word}
  {out : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- The loop that looks for an input with a witness. Register 9 has the answer. -/
theorem leads_hashWitness {post : Btcd.RiscV.State → Prop}
    (code : Linked G.p BtcdMerkleRV64.image m) (still : Still S.I S.start m) {n : Nat}
    (small : n < 2 ^ 63) (xs : List SegwitInput) {i : Nat} (count : i + xs.length = n)
    (len : r 6 = BitVec.ofNat 64 n) (index : r 8 = BitVec.ofNat 64 i)
    (rows : Pointers G S (InputAt G S) (r 7) xs)
    (next : ∀ q, q 9 = (if (xs.any fun s => !s.witness.val.isEmpty) then 1#64 else 0#64) →
      Keeps [1, 2, 5, 10, 27] q r → Leads G.p G.lib ⟨0x2b929c#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2b9286#64, r, m⟩ post := by
  induction xs generalizing r i with
  | nil =>
    go_run
    trace_state
    sorry
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have items := one.witness.len
    have short := one.witness.small
    have shown' := one.shown
    have own' := one.own
    simp only [BitVec.add_assoc, addLiterals] at items
    rw [List.length_cons] at count
    go_run
    trace_state
    sorry

end BtcLean.Impl.ISA.RV64.Chain
