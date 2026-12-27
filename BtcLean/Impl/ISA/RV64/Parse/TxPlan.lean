import BtcLean.Impl.ISA.RV64.Parse.ReadItems
import BtcLean.Transaction.Tx

/-!
  # The steps of Core's transaction decoder

  Core reads the version and then a vector of inputs. If this vector is empty,
  Core takes the next byte as flags. The decoder of the specification looks at
  the first two bytes behind the version instead. The lemmas of this module say
  that both give the same result.

  Checked claims:
  * `tx_none`, `tx_some`: the version is in front of everything else.
  * `rest_none`: the decoder refuses the transaction if it refuses the first
    vector of inputs.
  * `rest_legacy`: a vector with inputs belongs to a legacy transaction.
  * `rest_zero`: an empty vector is one zero byte.
  * `segwit_all`: the parts of a transaction with witnesses.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Serialize

variable {bs t rest r1 r2 r3 : List UInt8} {v : UInt32} {ins : CountedList TxIn}
  {outs : CountedList TxOut} {wits : List WitnessStack}

/-- The decoder behind the version. -/
def decodeRest (v : UInt32) (t : List UInt8) : Option (Tx × List UInt8) :=
  match t with
  | 0x00 :: 0x01 :: rest => decodeSegwit v rest
  | 0x00 :: 0x00 :: rest => decodeEmpty v rest
  | 0x00 :: _ => none
  | _ => decodeLegacy v t

/-- Too few bytes for the version. -/
theorem tx_none (no : Codec.decode (α := UInt32) bs = none) :
    Codec.decode (α := Tx) bs = none := by
  change decodeTx bs = _
  rw [decodeTx, Option.bind_eq_bind, no]
  rfl

/-- The version comes first. -/
theorem tx_some (yes : Codec.decode (α := UInt32) bs = some (v, t)) :
    Codec.decode (α := Tx) bs = decodeRest v t := by
  change decodeTx bs = _
  rw [decodeTx, Option.bind_eq_bind, yes, Option.bind_some]
  rfl

/-- One zero byte is an empty vector. -/
theorem inputs_zero : Codec.decode (α := CountedList TxIn) (0x00 :: rest) =
    some (⟨[], by simp⟩, rest) :=
  Codec.decode_encode (α := CountedList TxIn) ⟨[], by simp⟩ rest

/-- An empty vector is one zero byte. -/
theorem rest_zero (yes : Codec.decode t = some (ins, rest)) (empty : ins.val = []) :
    t = 0x00 :: rest := by
  have back := Codec.decode_canonical _ _ _ yes
  obtain ⟨l, small⟩ := ins
  subst empty
  exact back

/-- A refused vector. -/
theorem rest_none (no : Codec.decode (α := CountedList TxIn) t = none) :
    decodeRest v t = none := by
  have legacy : decodeLegacy v t = none := by
    rw [decodeLegacy, Option.bind_eq_bind, no]
    rfl
  unfold decodeRest
  split
  · rw [inputs_zero] at no
    cases no
  · rw [inputs_zero] at no
    cases no
  · rfl
  · exact legacy

/-- A vector with inputs. -/
theorem rest_legacy (yes : Codec.decode t = some (ins, rest)) (full : ins.val ≠ []) :
    decodeRest v t = (Codec.decode (α := CountedList TxOut) rest).bind fun y =>
      (Codec.decode (α := UInt32) y.2).map fun z => (.legacy ⟨v, ins, y.1, z.1⟩ full, z.2) := by
  have legacy : decodeLegacy v t = (Codec.decode (α := CountedList TxOut) rest).bind fun y =>
      (Codec.decode (α := UInt32) y.2).map fun z => (.legacy ⟨v, ins, y.1, z.1⟩ full, z.2) := by
    rw [decodeLegacy, Option.bind_eq_bind, yes, Option.bind_some]
    refine congrArg (Option.bind _) (funext fun y => ?_)
    obtain ⟨o, r⟩ := y
    change Option.bind (Codec.decode r) _ = _
    cases found : Codec.decode (α := UInt32) r with
    | none => rfl
    | some z =>
      change ((Tx.legacy? ⟨v, ins, o, z.1⟩).bind fun tx => some (tx, z.2)) = _
      rw [Tx.legacy?_eq_some full]
      rfl
  unfold decodeRest
  split
  · rw [inputs_zero] at yes
    cases yes
    exact absurd rfl full
  · rw [inputs_zero] at yes
    cases yes
    exact absurd rfl full
  · rw [inputs_zero] at yes
    cases yes
    exact absurd rfl full
  · exact legacy

/-- A flag other than 0 and 1. -/
theorem rest_flag {f : UInt8} (zero : f ≠ 0) (one : f ≠ 1) :
    decodeRest v (0x00 :: f :: rest) = none := by
  unfold decodeRest
  split
  · rename_i eq
    simp only [List.cons.injEq, true_and] at eq
    exact absurd eq.1 one
  · rename_i eq
    simp only [List.cons.injEq, true_and] at eq
    exact absurd eq.1 zero
  · rfl
  · rename_i other
    exact absurd rfl (other _)

/-- The witness form without its inputs. -/
theorem segwit_inputs (no : Codec.decode (α := CountedList TxIn) t = none) :
    decodeSegwit v t = none := by
  rw [decodeSegwit, Option.bind_eq_bind, no]
  rfl

/-- The witness form without its outputs. -/
theorem segwit_outputs (yes : Codec.decode t = some (ins, r1))
    (no : Codec.decode (α := CountedList TxOut) r1 = none) : decodeSegwit v t = none := by
  rw [decodeSegwit, Option.bind_eq_bind, yes, Option.bind_some]
  change Option.bind _ _ = _
  rw [no]
  rfl

/-- The witness form without its witnesses. -/
theorem segwit_witness (yes : Codec.decode t = some (ins, r1))
    (then' : Codec.decode r1 = some (outs, r2))
    (no : decodeElems (α := WitnessStack) ins.val.length r2 = none) :
    decodeSegwit v t = none := by
  rw [decodeSegwit, Option.bind_eq_bind, yes, Option.bind_some]
  change Option.bind _ _ = _
  rw [then', Option.bind_some]
  change Option.bind _ _ = _
  rw [no]
  rfl

/-- The parts of the witness form. -/
theorem segwit_all (yes : Codec.decode t = some (ins, r1))
    (then' : Codec.decode r1 = some (outs, r2))
    (last : decodeElems (α := WitnessStack) ins.val.length r2 = some (wits, r3)) :
    decodeSegwit v t = (Codec.decode (α := UInt32) r3).bind fun z =>
      if some : ∃ input, input ∈ (zipInputs ins wits).val ∧ input.witness.NonEmpty then
        .some (.segwit v (zipInputs ins wits) outs z.1 some, z.2)
      else none := by
  rw [decodeSegwit, Option.bind_eq_bind, yes, Option.bind_some]
  change Option.bind _ _ = _
  rw [then', Option.bind_some]
  change Option.bind _ _ = _
  rw [last, Option.bind_some]
  rfl

end BtcLean.Impl.ISA.RV64.Parse
