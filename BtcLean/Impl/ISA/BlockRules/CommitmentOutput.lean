import BtcLean.Block.WitnessCommitment

/-!
  # The witness commitment in the outputs of a coinbase

  The code tests the length of a script and its first six bytes. It walks over
  the outputs from the last one to the first.

  Checked claims:
  * `commitment_some`, `commitment_none`: the two tests decide whether an output
    has a commitment, and it lies behind the six bytes.
  * `lastCommitment_succ`: one step of the walk.
-/

namespace BtcLean.Impl.ISA.BlockRules

/-- The first bytes of a script with a witness commitment. -/
abbrev commitmentHeader : List UInt8 := [0x6a, 0x24, 0xaa, 0x21, 0xa9, 0xed]

/-- An output whose script passes both tests has a commitment. -/
theorem commitment_some {o : TxOut} (long : 38 ≤ o.scriptPubKey.code.val.length)
    (head : o.scriptPubKey.code.val.take 6 = commitmentHeader) :
    ∃ c : Bytes 32, o.witnessCommitment? = some c ∧
      c.val = (o.scriptPubKey.code.val.drop 6).take 32 := by
  have size : ((o.scriptPubKey.code.val.drop 6).take 32).length = 32 := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨⟨_, size⟩, ?_, rfl⟩
  rw [TxOut.witnessCommitment?, ite_eq_left head]
  exact (Bytes.ofListExact?_eq_some_iff _ _).mpr ⟨size, rfl⟩

/-- Any other output has none. -/
theorem commitment_none {o : TxOut} (h : ¬(38 ≤ o.scriptPubKey.code.val.length ∧
    o.scriptPubKey.code.val.take 6 = commitmentHeader)) : o.witnessCommitment? = none := by
  rw [TxOut.witnessCommitment?]
  split
  · next head =>
    have short : ((o.scriptPubKey.code.val.drop 6).take 32).length ≠ 32 := by
      rw [List.length_take, List.length_drop]
      have : ¬38 ≤ o.scriptPubKey.code.val.length := fun long => h ⟨long, head⟩
      omega
    rw [Bytes.ofListExact?, dite_eq_right short]
  · rfl

/-- The last commitment in a list of outputs. -/
def lastCommitment (outs : List TxOut) : Option (Bytes 32) :=
  outs.reverse.findSome? TxOut.witnessCommitment?

/-- The last commitment of a transaction. -/
theorem lastCommitment_outputs (tx : Tx) :
    lastCommitment tx.body.outputs.val = tx.recordedWitnessCommitment? := rfl

/-- The walk looks at one output more. -/
theorem lastCommitment_succ {outs : List TxOut} {j : Nat} (lt : j < outs.length) :
    lastCommitment (outs.take (j + 1)) =
      (outs[j].witnessCommitment?).or (lastCommitment (outs.take j)) := by
  rw [lastCommitment, List.take_succ_eq_append_getElem lt, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.findSome?_cons]
  cases outs[j].witnessCommitment? <;> rfl

end BtcLean.Impl.ISA.BlockRules
