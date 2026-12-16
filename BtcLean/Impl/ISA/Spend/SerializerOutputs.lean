import BtcLean.Impl.ISA.Spend.SerializerInputs

/-!
  # The output prefix of the transaction serialization

  Each output contributes a little-endian amount and a counted script.
  Bounding the sum of script lengths retains the transaction's original
  one MiB limit even when the effective vector has many records.

  Checked claims:
  * The full input vector and output count precede the first output.
  * The output records occur in order, followed by the lock time.
  * Every output prefix of the edited transaction fits in sixteen MiB.
-/

namespace BtcLean.Impl.ISA.Spend.SerializerOutputs

open BtcLean.Serialize BtcLean.Script.Sighash

variable {body : TxBody} {n i : Nat} {method : UInt32} {hash sig : List UInt8}

/-- The full input vector, total output count and first n outputs,
including the original transaction version. -/
def bytes (body : TxBody) (n : Nat) : List UInt8 :=
  Codec.encode body.version ++ Codec.encode body.inputs ++
    CompactSize.encode (UInt64.ofNat body.outputs.val.length) ++
    encodeElems (body.outputs.val.take n)

/-- Before the first output the full output count follows all inputs. -/
theorem start (body : TxBody) :
    bytes body 0 = Codec.encode body.version ++ Codec.encode body.inputs ++
      CompactSize.encode (UInt64.ofNat body.outputs.val.length) := by
  rw [bytes, List.take_zero, encodeElems, List.append_nil]

private theorem append (xs : List TxOut) (x : TxOut) :
    encodeElems (xs ++ [x]) = encodeElems xs ++ Codec.encode x := by
  induction xs with
  | nil => simp only [List.nil_append, encodeElems, List.append_nil]
  | cons a xs ih => rw [List.cons_append, encodeElems, ih, encodeElems, List.append_assoc]

/-- Advancing the cursor appends the exact next output at that position. -/
theorem step (active : n < body.outputs.val.length) :
    bytes body (n + 1) = bytes body n ++ Codec.encode body.outputs.val[n] := by
  rw [bytes, List.take_succ_eq_append_getElem active, append, bytes, List.append_assoc
    (Codec.encode body.version ++ Codec.encode body.inputs ++ _) (encodeElems _)]

/-- Amount, CompactSize script length and raw script encode one output. -/
theorem fields (x : TxOut) :
    Codec.encode x = Codec.encode x.value ++
      CompactSize.encode (UInt64.ofNat x.scriptPubKey.code.val.length) ++
      x.scriptPubKey.code.val := by
  change Codec.encode x.value ++ encodeCountedList x.scriptPubKey.code = _
  rw [encodeCountedList, Packed.encodeElems_uint8, List.append_assoc]

/-- Once all outputs have been encoded, the lock time completes the body. -/
theorem complete (body : TxBody) :
    bytes body body.outputs.val.length ++ Codec.encode body.lockTime = Codec.encode body := by
  change _ = Codec.encode body.version ++
    (Codec.encode body.inputs ++ (encodeCountedList body.outputs ++ Codec.encode body.lockTime))
  rw [bytes, List.take_length, encodeCountedList]
  simp only [List.append_assoc]

private def width (x : TxOut) := x.scriptPubKey.code.val.length

private theorem mapped (xs : List TxOut) (f : Nat → TxOut → TxOut)
    (small : ∀ j x, width (f j x) ≤ width x) :
    ((xs.mapIdx f).map width).sum ≤ (xs.map width).sum := by
  induction xs generalizing f with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.mapIdx_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (small 0 x) (ih _ (fun j => small (j + 1)))

private theorem taken (xs : List TxOut) (n : Nat) :
    ((xs.take n).map width).sum ≤ (xs.map width).sum := by
  have eq := congrArg (fun ys => (ys.map width).sum) (List.take_append_drop n xs)
  rw [List.map_append, List.sum_append] at eq
  exact eq ▸ Nat.le_add_right _ _

/-- NONE removes outputs and SINGLE can only truncate or blank scripts.
The resulting count and aggregate script length keep the original bounds. -/
theorem sizes (limits : TxLimits body) (i : Nat) (method : UInt32) :
    let xs := (LegacyOutputs.signing i method body.outputs).val
    xs.length ≤ 2 ^ 17 ∧
      (xs.map fun x => x.scriptPubKey.code.val.length).sum ≤ 2 ^ 20 := by
  dsimp only [LegacyOutputs.signing]
  split
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  split
  · dsimp only [LegacyOutputs.selected]
    rw [List.length_mapIdx]
    refine ⟨(List.length_take_le' _ _).trans limits.outputs, ?_⟩
    apply le_trans (mapped _ _ ?_) ((taken _ _).trans limits.locking)
    intro j x
    split
    · exact Nat.zero_le _
    exact le_rfl
  exact ⟨limits.outputs, limits.locking⟩

/-- Every active output script fits the one MiB transaction allowance. -/
theorem script (limits : TxLimits body) (size : hash.length = 20)
    (active : n < (LegacySigning.modified body i
      (LegacyInputs.keyHashScript hash sig size) method).outputs.val.length) :
    ((LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size)
      method).outputs.val[n].scriptPubKey.code.val.length) ≤ 2 ^ 20 := by
  have total := (sizes limits i method).2
  exact le_trans (List.le_sum_of_mem (List.mem_map.mpr
    ⟨_, List.getElem_mem active, rfl⟩)) total

/-- Each output requires at most seventeen bytes beyond the raw script. -/
theorem record (x : TxOut) :
    (Codec.encode x).length ≤ 17 + x.scriptPubKey.code.val.length := by
  have amount : (Codec.encode x.value).length = 8 := encodeBitVecLE_length _ _
  have count := CompactSize.encode_length_le (UInt64.ofNat x.scriptPubKey.code.val.length)
  rw [fields, List.length_append, List.length_append, amount]
  omega

private theorem elements (xs : List TxOut) :
    (encodeElems xs).length ≤ 17 * xs.length + (xs.map width).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have size : (Codec.encode x).length ≤ 17 + width x := record x
    rw [encodeElems, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- At every cursor the prefix through the effective outputs, including
the version and all counted inputs, is at most sixteen MiB. -/
theorem bound (limits : TxLimits body) (size : hash.length = 20) (n : Nat) :
    (bytes (LegacySigning.modified body i
      (LegacyInputs.keyHashScript hash sig size) method) n).length ≤ 2 ^ 24 := by
  let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) method
  have eq : SerializerInputs.bytes b b.inputs.val.length =
      Codec.encode b.version ++ Codec.encode b.inputs := by
    rw [SerializerInputs.bytes, List.take_length, List.append_assoc]
    rfl
  have earlier := SerializerInputs.bound (i := i) (sig := sig) (method := method)
    limits size b.inputs.val.length
  change (SerializerInputs.bytes b _).length ≤ _ at earlier
  rw [eq] at earlier
  have count := CompactSize.encode_length_le (UInt64.ofNat b.outputs.val.length)
  have len := (List.length_take_le' n b.outputs.val).trans (sizes limits i method).1
  have sum := (taken b.outputs.val n).trans (sizes limits i method).2
  have records := elements (b.outputs.val.take n)
  change (bytes b n).length ≤ 2 ^ 24
  rw [bytes, List.length_append, List.length_append]
  omega

end BtcLean.Impl.ISA.Spend.SerializerOutputs
