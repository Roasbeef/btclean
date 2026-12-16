import BtcLean.Impl.ISA.Spend.SignatureSpace

/-!
  # Capacity of the public key push

  Checked claims:
  * In a complete two-push script, the second slice uses all remaining bytes.
  * In particular its key length fits the actual capacity.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Impl.Btcd.RiscV BtcLean.Impl.ISA.Tokenizer

variable {sig : List UInt8} {signature key : Token}

private theorem nontrivial {bytes : List UInt8} (one : PushSequence bytes [key]) :
    OpcodeTable.width key.opcode ≠ 1 := by
  intro single
  cases bytes with
  | nil => exact List.cons_ne_nil _ _ (one.nil_iff.mp rfl)
  | cons op tail =>
    obtain ⟨head, rest, more, eq, read, pos, _⟩ := one.read
    obtain ⟨rfl, _⟩ := List.cons.inj eq
    rw [(Token.read_consumes read).1] at single
    rw [OpcodeTable.read_of_width_one op tail single] at read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
    exact Nat.lt_irrefl 0 pos

/-- The second complete push consumes all capacity after its header. -/
theorem PushSequence.keyCapacity (unlock : PushSequence sig [signature, key]) :
    sliceCapacity signature.byteSize sig.length key.opcode = word key.data.length := by
  have wide : OpcodeTable.width key.opcode ≠ 1 := by
    cases sig with
    | nil => exact (List.cons_ne_nil _ _ (unlock.nil_iff.mp rfl)).elim
    | cons op rest =>
      obtain ⟨_, _, _, eq, _, _, _, more⟩ := unlock.read
      obtain ⟨_, rfl⟩ := List.cons.inj eq
      exact nontrivial more
  have size := unlock.parses
  rw [Parses, unlock.readAll] at size
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at size
  rw [sliceCapacity, ite_eq_right wide]
  congr 1
  unfold Token.byteSize at *
  omega

/-- The key's actual length fits the tokenizer's slice capacity. -/
theorem PushSequence.keySpace (unlock : PushSequence sig [signature, key]) :
    (word key.data.length).toNat ≤
      (sliceCapacity signature.byteSize sig.length key.opcode).toNat :=
  unlock.keyCapacity.symm ▸ le_rfl

end BtcLean.Impl.ISA.Spend
