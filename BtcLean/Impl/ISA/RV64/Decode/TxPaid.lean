import BtcLean.Impl.ISA.RV64.Decode.BlockLoop

/-!
  # The budget behind one transaction of a block

  Checked claims:

  * `TxResult.paid`: after a transaction, the budget is enough for the other transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BlockRules
open BtcLean.Serialize
open Go

/-- The transaction reader returned to the block reader. The budget of the block reader was `k`, and
now it is `k'`. -/
structure TxPaid (G : Program) (S : Given) (m : Memory) (x b a : Word) (s : Arena) (left k : Nat)
    (bs : List UInt8) (q : Nat → Word) (heap : Memory) (t : Arena) (N : List (Word × Nat))
    (k' : Nat) : Prop where
  /-- The script buffer and the new objects. -/
  made : ArenaMade G m heap a (arenaRanges s) N t
  /-- The room in the heap. -/
  room : G.heap.room m + k' ≤ G.heap.room heap + k
  /-- The function can give its buffers away. -/
  spare : 10 * G.fee ≤ k'
  /-- The call returned an error or the next transaction. -/
  done : (q 10 ≠ 0#64 ∧ ∀ (tx : Tx) rest, Codec.decode bs = some (tx, rest) → slots tx = []) ∨
    (q 10 = 0#64 ∧ ∃ (tx : Tx) (rest : List UInt8), Codec.decode bs = some (tx, rest) ∧
      slots tx ≠ [] ∧ TxAt G (S.keep heap ((x, 64) :: N)) x tx ∧ BufferAt G S heap b rest ∧
        blockBudget G t.size rest left ≤ k')

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {s : Arena} {left k : Nat}
  {bs : List UInt8}

/-- After a transaction, the budget is enough for the other transactions. -/
theorem TxResult.paid (enough : blockBudget G s.size bs (left + 1) ≤ k + G.fee)
    (res : TxResult G S r m s (k - 10 * G.fee) (8 * (left * G.fee) + 13 * G.fee) bs q heap)
    (room : G.heap.room m ≤ G.heap.room heap + (k - 10 * G.fee)) :
    ∃ t N k', TxPaid G S m (r 10) (r 12) (r 8) s left k bs q heap t N k' := by
  unfold blockBudget at enough
  rw [Nat.add_mul, Nat.one_mul] at enough
  cases res with
  | refused bad t N none made =>
    exact ⟨t, N, 10 * G.fee, made, by omega, le_rfl, .inl ⟨bad, none⟩⟩
  | read fine tx rest t N found some done =>
    obtain ⟨made, ranges, buffer, more⟩ := done
    refine ⟨t, N, blockBudget G t.size rest left, ranges, ?_, ?_,
      .inr ⟨fine, tx, rest, found, some, made, buffer, le_rfl⟩⟩ <;> unfold blockBudget <;> omega

end BtcLean.Impl.ISA.RV64.Decode
