import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Coded
import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
  # Any block in the memory of the model

  The theorems about blocks assume that a block lies in memory as Core stores it. This
  module writes down the bytes for each block, so the assumption can hold.

  Checked claims:
  * `codeItem`, `codeStack`, `codeScript`, `codeInput`, `codeOutput`,
    `codeTx`, `codeRef`: bytes that satisfy `ItemAt`, `StackAt`, `ScriptAt`, `InputAt`,
    `OutputAt`, `TxAt` and `TxRefAt`.
  * `Holds.header`: the bytes of a header satisfy `HeaderAt`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {m : Memory} {a c n v al : Nat} {l l' : List (BitVec 8)} {bytes : List UInt8}

/-- The bytes of a hash. -/
def raw (bytes : List UInt8) : List (BitVec 8) := bytes.map UInt8.toBitVec

/-- As many as the hash has. -/
theorem raw_hash (h : Hash256) : (raw h.bytes).length = 32 := by
  rw [raw, List.length_map]
  exact h.length_val

private theorem word_of (x : UInt32) : BitVec.ofNat 64 x.toNat = x.toBitVec.setWidth 64 := by
  refine BitVec.eq_of_toNat_eq ?_
  have := x.toNat_lt
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rfl

/-- A number of 32 bits. -/
theorem Holds.short {x : UInt32} (h : Holds m a (le 4 x.toNat)) :
    readLE m (BitVec.ofNat 64 a) 4 = x.toBitVec.setWidth 64 :=
  (h.number (by decide) x.toNat_lt).trans (word_of x)

/-- Bytes in the lower part. -/
theorem Holds.bytesAt (h : Holds m a (raw bytes)) : BytesAt access (BitVec.ofNat 64 a) bytes m := by
  have size : (raw bytes).length = bytes.length := List.length_map _
  have := h.low
  have : high < 2 ^ 64 := by decide
  exact ⟨h.given (Nat.mod_one _) size.ge, by rw [h.address]; omega, h.spells⟩

/-- An item of a witness stack. -/
def codeItem : Coded (List UInt8) (ItemAt access) where
  size := 24
  head c x := vectorHead c (c + x.length)
  body _ x := padded x
  head_length _ _ := vectorHead_length _ _
  size_even := rfl
  body_even _ x := padded_even x
  holds {m a c x} ha hc first second := by
    have wide : high < 2 ^ 64 := by decide
    have room := second.left.low
    rw [List.length_map] at room
    refine ⟨first.given ha (vectorHead_length _ _).ge, BitVec.ofNat 64 c,
      first.left.number (by decide) (by omega), ?_, Holds.bytesAt second.left⟩
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact (first.after le_length).left.number (by decide) (by omega)

/-- A witness stack. -/
def codeStack : Coded (List (List UInt8)) (StackAt access) := codeItem.vector

/-- The record of a script. A short script lies in the record itself. -/
def scriptHead (c : Nat) (x : List UInt8) : List (BitVec 8) :=
  if x.length ≤ 28 then raw x ++ (List.replicate (28 - x.length) 0 ++ le 4 x.length)
  else le 8 c ++ (List.replicate 20 0 ++ le 4 (x.length + 29))

/-- A script. -/
def codeScript : Coded (List UInt8) (ScriptAt access) where
  size := 32
  head := scriptHead
  body _ x := if x.length ≤ 28 then [] else padded x
  head_length c x := by
    unfold scriptHead
    split
    · simp only [raw, List.length_append, List.length_map, List.length_replicate, le_length]
      omega
    · simp
  size_even := rfl
  body_even _ x := by
    split
    · rfl
    · exact padded_even x
  holds {m a c x} ha hc first second := by
    have given (h : (scriptHead c x).length = 32) := first.given (al := 8) ha h.ge
    unfold scriptHead at first given
    split at first
    · rename_i short
      rw [ite_eq_left short] at given
      have len : (raw x).length = x.length := List.length_map _
      refine ⟨given ?_, by omega, _, .inl ⟨?_, short, rfl⟩, Holds.bytesAt first.left⟩
      · simp only [raw, List.length_append, List.length_map, List.length_replicate, le_length]
        omega
      · have size := (first.after len).right.number (by decide) (by omega)
        rw [List.length_replicate, show a + x.length + (28 - x.length) = a + 28 by omega,
          BitVec.ofNat_add] at size
        exact size
    · rename_i long
      rw [ite_eq_right long] at given second
      have room := second.left.low
      rw [List.length_map] at room
      have low : high = 2 ^ 31 := rfl
      have some := second.some
      refine ⟨given (by simp), by omega, _, .inr ⟨?_, first.left.number (by decide) (by omega)⟩,
        Holds.bytesAt second.left⟩
      have size := (first.after le_length).right.number (by decide) (by omega)
      rw [List.length_replicate, Nat.add_assoc, BitVec.ofNat_add] at size
      exact size

/-- An input and its witness stack. -/
def codeInput : Coded (TxIn × List (List UInt8)) (fun a x m => InputAt access a x.1 m ∧
    StackAt access (a + 80#64) x.2 m) where
  size := 104
  head c x := raw x.1.prevout.txid.bytes ++ (le 4 x.1.prevout.vout.toNat ++ (le 4 0 ++
    (codeScript.head c x.1.scriptSig.code.val ++ (le 4 x.1.sequence.toNat ++ (le 4 0 ++
      codeStack.head (c + (codeScript.body c x.1.scriptSig.code.val).length) x.2)))))
  body c x := codeScript.body c x.1.scriptSig.code.val ++
    codeStack.body (c + (codeScript.body c x.1.scriptSig.code.val).length) x.2
  head_length c x := by
    simp only [List.length_append, raw_hash, le_length, Coded.head_length]
    rfl
  size_even := rfl
  body_even c x := by
    have := codeScript.body_even c x.1.scriptSig.code.val
    have := codeStack.body_even (c + (codeScript.body c x.1.scriptSig.code.val).length) x.2
    rw [List.length_append]
    omega
  holds {m a c x} ha hc first second := by
    have even := codeScript.body_even c x.1.scriptSig.code.val
    have record := first.given (al := 8) (n := 104) ha (by
      simp only [List.length_append, raw_hash, le_length, Coded.head_length]
      decide)
    have h1 := first.after (raw_hash _)
    have h2 := (h1.after le_length).after le_length
    have h3 := h2.after (codeScript.head_length _ _)
    have h4 := (h3.after le_length).after le_length
    rw [show a + 32 + 4 + 4 = a + 40 by omega] at h2 h3 h4
    rw [show a + 40 + codeScript.size = a + 72 from rfl] at h3 h4
    rw [show a + 72 + 4 + 4 = a + 80 by omega] at h4
    refine ⟨⟨record, first.left.spells, ?_, ?_, ?_⟩, ?_⟩ <;> rw [← BitVec.ofNat_add]
    · exact h1.left.short
    · exact codeScript.holds (by omega) hc h2.left second.left
    · exact h3.left.short
    · exact codeStack.holds (by omega) (by omega) h4 second.right

/-- An output. -/
def codeOutput : Coded TxOut (OutputAt access) where
  size := 40
  head c x := le 8 x.value.toNat ++ codeScript.head c x.scriptPubKey.code.val
  body c x := codeScript.body c x.scriptPubKey.code.val
  head_length c x := by
    rw [List.length_append, le_length, codeScript.head_length]
    rfl
  size_even := rfl
  body_even c x := codeScript.body_even _ _
  holds {m a c x} ha hc first second := by
    refine ⟨first.given ha ?_, ?_, ?_⟩
    · rw [List.length_append, le_length, codeScript.head_length]
      exact le_rfl
    · refine (first.left.number (by decide) x.value.toNat_lt).trans (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.value.toNat_lt]
      rfl
    · rw [← BitVec.ofNat_add]
      exact codeScript.holds (by omega) hc (first.after le_length) second

private theorem rows_split {α β : Type} {R : Word → α → Memory → Prop}
    {S : Word → β → Memory → Prop} {step : Nat} {o a : Word} (l : List (α × β))
    (h : Rows access (fun a (x : α × β) m => R a x.1 m ∧ S (a + o) x.2 m) step a l m) :
    Rows access R step a (l.map Prod.fst) m ∧ Rows access S step (a + o) (l.map Prod.snd) m := by
  induction l generalizing a with
  | nil => exact ⟨trivial, trivial⟩
  | cons x l ih =>
    obtain ⟨one, two⟩ := ih h.2
    refine ⟨⟨h.1.1, one⟩, h.1.2, ?_⟩
    rwa [BitVec.add_assoc, BitVec.add_comm o, ← BitVec.add_assoc]

/-- The inputs with their witness stacks. -/
def spends (tx : Tx) : List (TxIn × List (List UInt8)) :=
  tx.body.inputs.val.zip (witnessStacks tx)

/-- They have all inputs and all stacks. -/
theorem spends_split (tx : Tx) : (spends tx).map Prod.fst = tx.body.inputs.val ∧
    (spends tx).map Prod.snd = witnessStacks tx := by
  have : tx.body.inputs.val.length = (witnessStacks tx).length := by simp [witnessStacks]
  exact ⟨List.map_fst_zip this.le, List.map_snd_zip this.ge⟩

/-- A transaction. -/
def codeTx : Coded Tx (TxAt access) where
  size := 128
  head c x := codeInput.vector.head c (spends x) ++
    (codeOutput.vector.head (c + (codeInput.vector.body c (spends x)).length) x.body.outputs.val ++
      (le 4 x.body.version.toNat ++ (le 4 x.body.lockTime.toNat ++
        (le 1 x.isSegWit.toNat ++ (raw x.txid.bytes ++ (raw x.wtxid.bytes ++ le 7 0))))))
  body c x := codeInput.vector.body c (spends x) ++
    codeOutput.vector.body (c + (codeInput.vector.body c (spends x)).length) x.body.outputs.val
  head_length c x := by
    simp only [List.length_append, raw_hash, le_length, Coded.head_length]
    rfl
  size_even := rfl
  body_even c x := by
    have := codeInput.vector.body_even c (spends x)
    have := codeOutput.vector.body_even (c + (codeInput.vector.body c (spends x)).length)
      x.body.outputs.val
    rw [List.length_append]
    omega
  holds {m a c x} ha hc first second := by
    have even := codeInput.vector.body_even c (spends x)
    have object := first.given (al := 8) (n := 128) ha (by
      simp only [List.length_append, raw_hash, le_length, Coded.head_length]
      decide)
    have h1 := first.after (codeInput.vector.head_length _ _)
    have h2 := h1.after (codeOutput.vector.head_length _ _)
    rw [show a + codeInput.vector.size = a + 24 from rfl] at h1 h2
    rw [show a + 24 + codeOutput.vector.size = a + 48 from rfl] at h2
    have h3 := h2.after le_length
    have h4 := h3.after le_length
    have h5 := h4.after le_length
    have h6 := h5.after (raw_hash _)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h3 h4 h5 h6
    have ins := codeInput.vector.holds ha hc first.left second.left
    obtain ⟨b, start, stop, room, rows⟩ := ins.rows
    obtain ⟨one, two⟩ := rows_split _ rows
    obtain ⟨fst, snd⟩ := spends_split x
    rw [fst] at one
    rw [snd] at two
    have size : (spends x).length = x.body.inputs.val.length := by
      rw [← fst, List.length_map]
    rw [size] at stop room
    refine ⟨object, ⟨ins.header, b, start, stop, room, one⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [start]
      exact two
    all_goals rw [← BitVec.ofNat_add]
    · exact codeOutput.vector.holds (by omega) (by omega) h1.left second.right
    · exact h2.left.short
    · exact h3.left.short
    · refine (h4.left.number (by decide) (by cases x.isSegWit <;> decide)).trans ?_
      cases x.isSegWit <;> rfl
    · exact h5.left.spells
    · exact h6.left.spells

/-- A pointer to a transaction. The model has no counter for it. -/
def codeRef : Coded Tx (TxRefAt access) where
  size := 16
  head c _ := le 8 c ++ le 8 0
  body c x := codeTx.head (c + 128) x ++ codeTx.body (c + 128) x
  head_length _ _ := by simp
  size_even := rfl
  body_even c x := by
    have := codeTx.body_even (c + 128) x
    rw [List.length_append, codeTx.head_length]
    change (128 + _) % 8 = 0
    omega
  holds {m a c x} ha hc first second := by
    have wide : high < 2 ^ 64 := by decide
    have := second.low
    refine ⟨first.given ha (by simp), BitVec.ofNat 64 c, first.left.number (by decide) (by omega),
      codeTx.holds hc (by omega) second.left (second.after (codeTx.head_length _ _))⟩

/-- A header. -/
def headerBytes (x : BlockHeader) : List (BitVec 8) :=
  le 4 x.version.toNat ++ (raw x.prevBlockHash.bytes ++ (raw x.merkleRoot.bytes ++
    (le 4 x.time.toNat ++ (le 4 x.bits.toNat ++ le 4 x.nonce.toNat))))

/-- It has 80 bytes. -/
theorem headerBytes_length (x : BlockHeader) : (headerBytes x).length = 80 := by
  simp only [headerBytes, List.length_append, raw_hash, le_length]

/-- The bytes of a header. -/
theorem Holds.header {x : BlockHeader} (ha : a % 4 = 0) (h : Holds m a (headerBytes x)) :
    HeaderAt access (BitVec.ofNat 64 a) x m := by
  have object := h.given (al := 4) ha (headerBytes_length x).ge
  have h1 := h.after le_length
  have h2 := h1.after (raw_hash _)
  have h3 := h2.after (raw_hash _)
  have h4 := h3.after le_length
  have h5 := h4.after le_length
  simp only [Nat.add_assoc, Nat.reduceAdd] at h2 h3 h4 h5
  refine ⟨object, h.left.short, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← BitVec.ofNat_add]
  · exact h1.left.spells
  · exact h2.left.spells
  · exact h3.left.short
  · exact h4.left.short
  · exact h5.short

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
