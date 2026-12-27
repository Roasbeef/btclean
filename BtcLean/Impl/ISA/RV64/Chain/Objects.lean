import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Script.Spend.SpendContext
import BtcLean.Transaction.Txid
import BtcLean.Block.BlockHeader

/-!
  # Transactions in the memory of Core on RV64

  Validation reads the objects that deserialization built. A vector is a
  header with the start and the end of its records. A script is a prevector
  with inline or external bytes. The predicates say that the memory at an
  address represents a value of the specification. The program never writes
  these ranges during validation.

  Checked claims:
  * Every predicate survives all changes of writable bytes.
  * A walk over the records of a vector reaches its end only behind the last
    record.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core (Storage)
open Wide

variable {p : Permissions} {m heap : Memory} {a b : Word} {al n k step : Nat} {α : Type}
  {row : Word → α → Memory → Prop} {x : α} {xs : List α} {r : Word × Nat} {bytes : List UInt8}

/-- The program may read these bytes and never writes them. -/
structure Given (p : Permissions) (al : Nat) (r : Word × Nat) : Prop where
  /-- The bytes can be read. -/
  shown : Shown p.readable al r
  /-- They are never written. -/
  fixed : Fixed p.writable r

/-- Every byte of a given range keeps its value. -/
theorem Given.byte (h : Given p al (a, n)) (keep : Frozen p m heap) {i : Nat} (lt : i < n) :
    heap (a + word i) = m (a + word i) := keep _ (h.fixed _ (hits_offset lt))

private theorem read_keep (h : ∀ i < n, heap (a + word i) = m (a + word i)) :
    readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih fun i lt => h i (by omega)]
    exact congrArg (fun b : BitVec 8 => readLE m a n ||| (b.zeroExtend 64 <<< (8 * n)))
      (h n (by omega))

/-- So does every field. -/
theorem Given.field (h : Given p al (a, n)) (keep : Frozen p m heap) (o k : Nat)
    (fit : o + k ≤ n) : readLE heap (a + word o) k = readLE m (a + word o) k :=
  read_keep fun i lt => by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    exact h.byte keep (by omega)

/-- And the first field. -/
theorem Given.first (h : Given p al (a, n)) (keep : Frozen p m heap) (k : Nat)
    (fit : k ≤ n) : readLE heap a k = readLE m a k :=
  read_keep fun _ lt => h.byte keep (by omega)

/-- The bytes at `a`. -/
def Spells (a : Word) (bytes : List UInt8) (m : Memory) : Prop :=
  ∀ i, ∀ lt : i < bytes.length, m (a + word i) = bytes[i].toBitVec

/-- The bytes at `a` in a range that the program only reads. -/
structure BytesAt (p : Permissions) (a : Word) (bytes : List UInt8) (m : Memory) : Prop where
  /-- The range. -/
  given : Given p 1 (a, bytes.length)
  /-- It ends below the last address. -/
  room : a.toNat + bytes.length < 2 ^ 64
  /-- The contents. -/
  same : Spells a bytes m

/-- The bytes survive changes of writable bytes. -/
theorem BytesAt.frozen (h : BytesAt p a bytes m) (keep : Frozen p m heap) :
    BytesAt p a bytes heap :=
  { h with same := fun i lt => (h.given.byte keep lt).trans (h.same i lt) }

/-- A script object of 32 bytes with its contents. -/
structure ScriptAt (p : Permissions) (a : Word) (bytes : List UInt8) (m : Memory) : Prop where
  /-- The object. -/
  object : Given p 8 (a, 32)
  /-- The size fits a signed number of 32 bits. -/
  small : bytes.length < 2 ^ 31
  /-- The object leads to the contents. -/
  stored : ∃ data, Storage m a data bytes.length ∧ BytesAt p data bytes m

/-- A script survives changes of writable bytes. -/
theorem ScriptAt.frozen (h : ScriptAt p a bytes m) (keep : Frozen p m heap) :
    ScriptAt p a bytes heap := by
  obtain ⟨data, stored, text⟩ := h.stored
  refine ⟨h.object, h.small, data, ?_, text.frozen keep⟩
  have size := h.object.field keep 28 4 (by decide)
  have ptr := h.object.first keep 8 (by decide)
  unfold Storage at stored ⊢
  rw [show a + 28 = a + word 28 from rfl] at stored ⊢
  rwa [size, ptr]

/-- A predicate that survives changes of writable bytes. -/
class Steady (p : Permissions) (row : Word → α → Memory → Prop) : Prop where
  /-- It holds afterwards. -/
  keep : ∀ {a : Word} {x : α} {m heap : Memory}, row a x m → Frozen p m heap → row a x heap

/-- Records of `step` bytes in a row. -/
def Rows (p : Permissions) (row : Word → α → Memory → Prop) (step : Nat) :
    Word → List α → Memory → Prop
  | _, [], _ => True
  | a, x :: xs, m => row a x m ∧ Rows p row step (a + BitVec.ofNat 64 step) xs m

/-- Records survive changes of writable bytes. -/
theorem Rows.frozen [Steady p row] (h : Rows p row step a xs m) (keep : Frozen p m heap) :
    Rows p row step a xs heap := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih => exact ⟨Steady.keep h.1 keep, ih h.2⟩

/-- Behind the first of several records the end is not reached. -/
theorem more_rows (pos : 0 < step) (room : a.toNat + step * (n + 2) < 2 ^ 63) :
    a + BitVec.ofNat 64 (step * (n + 2)) ≠ a + BitVec.ofNat 64 step := by
  intro eq
  have eq := congrArg BitVec.toNat eq
  have : step * (n + 2) = step * n + step + step := by rw [Nat.mul_add]; omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
  rw [Nat.mod_eq_of_lt (by omega : step * (n + 2) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : step < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at eq
  omega

/-- In front of a record the end is not reached. -/
theorem some_rows (pos : 0 < step) (room : a.toNat + step * (n + 1) < 2 ^ 63) :
    a + BitVec.ofNat 64 (step * (n + 1)) ≠ a := by
  intro eq
  have eq := congrArg BitVec.toNat eq
  rw [Nat.mul_succ] at room eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
  omega

/-- The end of the remaining records. -/
theorem next_rows : a + BitVec.ofNat 64 (step * (n + 1)) =
    a + (BitVec.ofNat 64 step + BitVec.ofNat 64 (step * n)) := by
  rw [← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]

/-- The remaining records fit. -/
theorem next_room (room : a.toNat + step * (n + 1) < 2 ^ 63) :
    (a + BitVec.ofNat 64 step).toNat + step * n < 2 ^ 63 := by
  rw [Nat.mul_succ] at room
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A vector: the header with its start and its end, and the records. They lie in
the lower half of the addresses, as everything in a user process does. -/
structure VectorAt (p : Permissions) (row : Word → α → Memory → Prop) (step : Nat) (a : Word)
    (xs : List α) (m : Memory) : Prop where
  /-- The header. -/
  header : Given p 8 (a, 24)
  /-- The records. -/
  rows : ∃ b, readLE m a 8 = b ∧ readLE m (a + 8#64) 8 = b + BitVec.ofNat 64 (step * xs.length) ∧
    b.toNat + step * xs.length < 2 ^ 63 ∧ Rows p row step b xs m

/-- A vector survives changes of writable bytes. -/
theorem VectorAt.frozen [Steady p row] (h : VectorAt p row step a xs m)
    (keep : Frozen p m heap) : VectorAt p row step a xs heap := by
  obtain ⟨b, first, last, room, rows⟩ := h.rows
  exact ⟨h.header, b, (h.header.first keep 8 (by decide)).trans first,
    (h.header.field keep 8 8 (by decide)).trans last, room, rows.frozen keep⟩

/-- An item of a witness stack is a vector of bytes. -/
structure ItemAt (p : Permissions) (a : Word) (bytes : List UInt8) (m : Memory) : Prop where
  /-- The header. -/
  header : Given p 8 (a, 24)
  /-- The bytes. -/
  stored : ∃ b, readLE m a 8 = b ∧ readLE m (a + 8#64) 8 = b + BitVec.ofNat 64 bytes.length ∧
    BytesAt p b bytes m

/-- An item survives changes of writable bytes. -/
theorem ItemAt.frozen (h : ItemAt p a bytes m) (keep : Frozen p m heap) :
    ItemAt p a bytes heap := by
  obtain ⟨b, first, last, text⟩ := h.stored
  exact ⟨h.header, b, (h.header.first keep 8 (by decide)).trans first,
    (h.header.field keep 8 8 (by decide)).trans last, text.frozen keep⟩

instance steadyItem : Steady p (ItemAt p) := ⟨ItemAt.frozen⟩

/-- A witness stack is a vector of items. -/
abbrev StackAt (p : Permissions) : Word → List (List UInt8) → Memory → Prop :=
  VectorAt p (ItemAt p) 24

instance steadyStack : Steady p (StackAt p) := ⟨VectorAt.frozen⟩

/-- An input record of 104 bytes. The witness stack at offset 80 has its own
predicate. -/
structure InputAt (p : Permissions) (a : Word) (x : TxIn) (m : Memory) : Prop where
  /-- The record. -/
  record : Given p 8 (a, 104)
  /-- The hash of the spent transaction. -/
  txid : Spells a x.prevout.txid.bytes m
  /-- The number of the spent output. -/
  vout : readLE m (a + 32#64) 4 = x.prevout.vout.toBitVec.setWidth 64
  /-- The unlocking script. -/
  script : ScriptAt p (a + 40#64) x.scriptSig.code.val m
  /-- The sequence number. -/
  sequence : readLE m (a + 72#64) 4 = x.sequence.toBitVec.setWidth 64

/-- An input survives changes of writable bytes. -/
theorem InputAt.frozen {x : TxIn} (h : InputAt p a x m) (keep : Frozen p m heap) :
    InputAt p a x heap := by
  refine ⟨h.record, fun i lt => ?_, ?_, h.script.frozen keep, ?_⟩
  · have := x.prevout.txid.length_val
    exact (h.record.byte keep (by rw [Hash256.bytes, this] at lt; omega)).trans (h.txid i lt)
  · exact (h.record.field keep 32 4 (by decide)).trans h.vout
  · exact (h.record.field keep 72 4 (by decide)).trans h.sequence

instance steadyInput : Steady p (InputAt p) := ⟨InputAt.frozen⟩

/-- An output record of 40 bytes. -/
structure OutputAt (p : Permissions) (a : Word) (x : TxOut) (m : Memory) : Prop where
  /-- The record. -/
  record : Given p 8 (a, 40)
  /-- The amount. -/
  value : readLE m a 8 = x.value.toBitVec
  /-- The locking script. -/
  script : ScriptAt p (a + 8#64) x.scriptPubKey.code.val m

/-- An output survives changes of writable bytes. -/
theorem OutputAt.frozen {x : TxOut} (h : OutputAt p a x m) (keep : Frozen p m heap) :
    OutputAt p a x heap :=
  ⟨h.record, (h.record.first keep 8 (by decide)).trans h.value, h.script.frozen keep⟩

instance steadyOutput : Steady p (OutputAt p) := ⟨OutputAt.frozen⟩

/-- The witness stacks of a transaction, one for each input. -/
def witnessStacks (tx : Tx) : List (List (List UInt8)) :=
  (List.range tx.body.inputs.val.length).map tx.inputWitness

/-- A transaction object of 128 bytes. It stores the two hashes that its
constructor computed. -/
structure TxAt (p : Permissions) (a : Word) (tx : Tx) (m : Memory) : Prop where
  /-- The object. -/
  object : Given p 8 (a, 128)
  /-- The inputs. -/
  inputs : VectorAt p (InputAt p) 104 a tx.body.inputs.val m
  /-- The witness stacks inside the input records. -/
  witness : Rows p (StackAt p) 104 (readLE m a 8 + 80#64) (witnessStacks tx) m
  /-- The outputs. -/
  outputs : VectorAt p (OutputAt p) 40 (a + 24#64) tx.body.outputs.val m
  /-- The version. -/
  version : readLE m (a + 48#64) 4 = tx.body.version.toBitVec.setWidth 64
  /-- The lock time. -/
  lockTime : readLE m (a + 52#64) 4 = tx.body.lockTime.toBitVec.setWidth 64
  /-- The flag for witness data. -/
  segwit : readLE m (a + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64
  /-- The hash without witness data. -/
  txid : Spells (a + 57#64) tx.txid.bytes m
  /-- The hash with witness data. -/
  wtxid : Spells (a + 89#64) tx.wtxid.bytes m

private theorem spells_keep (h : Given p al (a, n)) (keep : Frozen p m heap) (o : Nat)
    (fit : o + bytes.length ≤ n) (k : Spells (a + word o) bytes m) :
    Spells (a + word o) bytes heap := fun i lt => by
  rw [← k i lt, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  exact h.byte keep (by omega)

/-- A transaction survives changes of writable bytes. -/
theorem TxAt.frozen {tx : Tx} (h : TxAt p a tx m) (keep : Frozen p m heap) :
    TxAt p a tx heap := by
  have field (o k : Nat) (fit : o + k ≤ 128) := h.object.field keep o k fit
  refine ⟨h.object, h.inputs.frozen keep, ?_, h.outputs.frozen keep,
    (field 48 4 (by decide)).trans h.version, (field 52 4 (by decide)).trans h.lockTime,
    (field 56 1 (by decide)).trans h.segwit, ?_, ?_⟩
  · rw [h.object.first keep 8 (by decide)]
    exact h.witness.frozen keep
  · exact spells_keep h.object keep 57 (by rw [Hash256.bytes, Hash256.length_val]; decide) h.txid
  · exact spells_keep h.object keep 89 (by rw [Hash256.bytes, Hash256.length_val]; decide) h.wtxid

instance steadyTx : Steady p (TxAt p) := ⟨TxAt.frozen⟩

/-- A shared pointer to a transaction. -/
structure TxRefAt (p : Permissions) (a : Word) (tx : Tx) (m : Memory) : Prop where
  /-- The pointer and the address of its counter. -/
  record : Given p 8 (a, 16)
  /-- The transaction. -/
  target : ∃ b, readLE m a 8 = b ∧ TxAt p b tx m

/-- The pointer survives changes of writable bytes. -/
theorem TxRefAt.frozen {tx : Tx} (h : TxRefAt p a tx m) (keep : Frozen p m heap) :
    TxRefAt p a tx heap := by
  obtain ⟨b, ptr, tx⟩ := h.target
  exact ⟨h.record, b, (h.record.first keep 8 (by decide)).trans ptr, tx.frozen keep⟩

instance steadyTxRef : Steady p (TxRefAt p) := ⟨TxRefAt.frozen⟩

/-- A header of 80 bytes. -/
structure HeaderAt (p : Permissions) (a : Word) (x : BlockHeader) (m : Memory) : Prop where
  /-- The object. -/
  object : Given p 4 (a, 80)
  /-- The version. -/
  version : readLE m a 4 = x.version.toBitVec.setWidth 64
  /-- The hash of the previous header. -/
  previous : Spells (a + 4#64) x.prevBlockHash.bytes m
  /-- The merkle root. -/
  root : Spells (a + 36#64) x.merkleRoot.bytes m
  /-- The time. -/
  time : readLE m (a + 68#64) 4 = x.time.toBitVec.setWidth 64
  /-- The compact target. -/
  bits : readLE m (a + 72#64) 4 = x.bits.toBitVec.setWidth 64
  /-- The nonce. -/
  nonce : readLE m (a + 76#64) 4 = x.nonce.toBitVec.setWidth 64

/-- A header survives changes of writable bytes. -/
theorem HeaderAt.frozen {x : BlockHeader} (h : HeaderAt p a x m) (keep : Frozen p m heap) :
    HeaderAt p a x heap := by
  have field (o k : Nat) (fit : o + k ≤ 80) := h.object.field keep o k fit
  refine ⟨h.object, (h.object.first keep 4 (by decide)).trans h.version, ?_, ?_,
    (field 68 4 (by decide)).trans h.time, (field 72 4 (by decide)).trans h.bits,
    (field 76 4 (by decide)).trans h.nonce⟩
  · exact spells_keep h.object keep 4 (by rw [Hash256.bytes, Hash256.length_val]; decide)
      h.previous
  · exact spells_keep h.object keep 36 (by rw [Hash256.bytes, Hash256.length_val]; decide) h.root

/-- The transactions of a block. -/
abbrev TxsAt (p : Permissions) : Word → List Tx → Memory → Prop := VectorAt p (TxRefAt p) 16

end BtcLean.Impl.ISA.RV64.Chain
