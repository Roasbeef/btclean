import BtcLean.Impl.ISA.Direct

/-!
  # Receiver fields after a Script push

  Both fork builds spill the receiver before the first payload bound.
  Go slices expose the payload's length and its remaining capacity
  separately. The caller can read the payload through the stored pointer.

  Checked claims:
  * Both spills and the ordinal increment preserve the live inputs.
  * Publication preserves disjoint reads and every script byte.
  * A complete direct push yields the Lean token. Every byte of its
    payload is accessible from the new slice at the corresponding index.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)

/-- The offset and opcode stores precede the slice length and capacity. -/
def setOpcode (m : Memory) (tok ptr : Word) (endPos : Nat) : Memory :=
  store64 (storeLE 4 m (tok + 28) (word endPos)) (tok + 40) ptr

/-- Write the slice bounds before its backing pointer. -/
def setLengths (m : Memory) (tok : Word) (n remaining : Nat) : Memory :=
  store64 (store64 m (tok + 56) (word n)) (tok + 64) (word remaining)

/-- The final slice store uses the pointer computed by the machine.
An empty slice with no spare capacity can retain an earlier address. -/
def publishSlice (m : Memory) (tok ptr address : Word) (start n cap : Nat) : Memory :=
  let op := setOpcode m tok ptr (start + n)
  store64 (setLengths op tok n (cap - start)) (tok + 48) address

/-- Direct pushes have a positive length, so the machine always advances
the data pointer to the start of the payload. -/
def pushMemory (m : Memory) (tok ptr data : Word) (start n cap : Nat) : Memory :=
  publishSlice m tok ptr (data + word start) start n cap

/-- Offset and opcode writes preserve a disjoint read. -/
theorem read_opcode {a tok : Word} {n : Nat} (safe : DisjointRead tok 88 a n)
    (m : Memory) (ptr : Word) (endPos : Nat) :
    readLE (setOpcode m tok ptr endPos) a n = readLE m a n :=
  ((safe.storeField 40 8 (by decide)).read_store _ _).trans <|
    (safe.storeField 28 4 (by decide)).read_store _ _

/-- The length and capacity writes preserve any disjoint read. -/
theorem read_lengths {a tok : Word} {n : Nat} (safe : DisjointRead tok 88 a n)
    (m : Memory) (len remaining : Nat) :
    readLE (setLengths m tok len remaining) a n = readLE m a n :=
  ((safe.storeField 64 8 (by decide)).read_store _ _).trans <|
    (safe.storeField 56 8 (by decide)).read_store _ _

/-- All stores that publish a push preserve reads outside the receiver. -/
theorem read_slice {a tok : Word} {k : Nat} (safe : DisjointRead tok 88 a k)
    (m : Memory) (ptr address : Word) (start n cap : Nat) :
    readLE (publishSlice m tok ptr address start n cap) a k = readLE m a k :=
  ((safe.storeField 48 8 (by decide)).read_store _ _).trans <|
    (read_lengths safe _ _ _).trans (read_opcode safe _ _ _)

/-- A direct push preserves a read disjoint from the receiver. -/
theorem read_push {a tok : Word} {k : Nat} (safe : DisjointRead tok 88 a k)
    (m : Memory) (ptr data : Word) (start n cap : Nat) :
    readLE (pushMemory m tok ptr data start n cap) a k = readLE m a k :=
  read_slice safe m ptr (data + word start) start n cap

/-- Total width minus the opcode byte is the length of the pushed data. -/
theorem word_pred (n : Nat) : word (n + 1) + (-1) = word n := by
  rw [BitVec.add_neg_eq_sub]
  exact word_sub (Nat.le_add_left 1 n) |>.trans (by simp)

/-- If a fixed payload fits, the two linked bounds checks on its subslice
cannot select a panic path. -/
theorem slice_bounds {pos size cap n : Nat} (lt : pos < size) (le : size ≤ cap)
    (fit : cap < 2 ^ 63) (full : n ≤ size - (pos + 1)) :
    (word (n + 1)).toNat ≤ (word (cap - pos)).toNat ∧ 1 ≤ (word (n + 1)).toNat := by
  simp only [word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : cap - pos < 2 ^ 64)]
  omega

/-- Script, table and live runtime fields read on the payload path. -/
structure Input (m : Memory) (tok data slot base hits flag : Word) (bytes : List UInt8)
    (pos cap : Nat) : Prop where
  /-- The receiver points to this script at the stated cursor. -/
  view : ScriptView m tok data bytes pos
  /-- The initialized opcode and success tables are readable. -/
  live : LiveTables m slot base hits
  /-- The slice header carries the original capacity. -/
  capacity : readLE m (tok + 16) 8 = word cap
  /-- The error interface has no dynamic type. -/
  clear : readLE m (tok + 72) 8 = 0
  /-- The write barrier is disabled for this call. -/
  disabled : readLE m flag 4 = 0

/-- The stack slot is outside the tokenizer, script, tables and barrier flag. -/
def StackSlot (a tok data slot base hits flag : Word) (len : Nat) : Prop :=
  Apart a tok 88 ∧ OutsideTables a 8 data len slot base hits ∧ Apart a flag 4

variable {m : Memory} {tok data slot base hits flag a : Word} {bytes : List UInt8} {pos cap : Nat}

/-- Saving a register in a disjoint stack slot preserves all inputs. -/
theorem Input.spill (h : Input m tok data slot base hits flag bytes pos cap)
    (safe : StackSlot a tok data slot base hits flag bytes.length) (v : Word) :
    Input (store64 m a v) tok data slot base hits flag bytes pos cap := by
  obtain ⟨obj, outside, barrier⟩ := safe
  have header : Apart a tok 32 := fun i hi => obj i (by omega)
  exact ⟨view_after h.view header outside.1 v, h.live.after outside v,
    ((obj.field 16 8 (by decide)).read_store m v).trans h.capacity,
    ((obj.field 72 8 (by decide)).read_store m v).trans h.clear,
    (barrier.read_store m v).trans h.disabled⟩

/-- The initial frame spill and ordinal increment leave the inputs available
for the bounds check. -/
theorem Input.advanced (h : Input m tok data slot base hits flag bytes pos cap)
    (stack : StackSlot a tok data slot base hits flag bytes.length)
    (safe : OutsideTables tok 88 data bytes.length slot base hits)
    (off : DisjointRead tok 88 flag 4) (saved ordinal : Word) :
    Input (storeLE 4 (store64 m a saved) (tok + 32) ordinal) tok data slot base hits flag
      bytes pos cap := by
  have next := h.spill stack saved
  have vals := after_advance h.view h.live stack.1 stack.2.1 safe saved ordinal
  refine ⟨vals.1, vals.2, ?_, ?_, ((off.storeField 32 4 (by decide)).read_store _ _).trans
    next.disabled⟩
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact next.capacity
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact next.clear

/-- Every opcode width field lies inside the linked record table. -/
theorem OutsideTables.width {k : Nat} (safe : OutsideTables a k data bytes.length slot base hits)
    (op : UInt8) : DisjointRead a k (record base op + 24) 8 := by
  have eq : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have offset : record base op = base + BitVec.ofNat 64 (op.toNat * 32) := by
    rw [record, eq, BitVec.ofNat_mul]
    rfl
  have small := op.toNat_lt
  rw [offset]
  exact (safe.2.2.1.field (op.toNat * 32) 32 (by omega)).field 24 8 (by decide)

/-- The returned pointer, length and capacity select exactly the bytes read
by the Lean parser. The cursor points to the suffix after those bytes. -/
def SliceResult (before out : Memory) (tok data slot base hits flag : Word) (bytes : List UInt8)
    (pos cap start n : Nat) (op : UInt8) (address : Word) : Prop :=
  let payload := (bytes.drop start).take n
  Script.Token.read op (bytes.drop (pos + 1)) =
    some (⟨op, payload⟩, bytes.drop (start + n)) ∧
  Input out tok data slot base hits flag bytes (start + n) cap ∧
  (readLE out (tok + 32) 4).truncate 32 = (readLE before (tok + 32) 4).truncate 32 + 1 ∧
  readLE out (tok + 40) 8 = record base op ∧ readLE out (tok + 48) 8 = address ∧
  readLE out (tok + 56) 8 = word payload.length ∧ readLE out (tok + 64) 8 = word (cap - start) ∧
  ∀ (i : Nat) (hi : i < payload.length), out (address + word i) = payload[i].toBitVec

/-- The result of a direct push includes the exact payload address. -/
def PushResult (before out : Memory) (tok data slot base hits flag : Word) (bytes : List UInt8)
    (pos cap start n : Nat) (op : UInt8) : Prop :=
  SliceResult before out tok data slot base hits flag bytes pos cap start n op (data + word start)

private theorem pushView (view : ScriptView m tok data bytes pos)
    (safe : DisjointRead tok 88 data bytes.length) (ptr address : Word) (start n : Nat)
    (bound : start + n < 2 ^ 31) :
    ScriptView (publishSlice m tok ptr address start n cap) tok data bytes (start + n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have basePtr := view.basePtr
    rw [← show tok + 0 = tok from BitVec.add_zero _] at basePtr
    conv_lhs => arg 2; rw [← show tok + 0 = tok from BitVec.add_zero _]
    dsimp only [publishSlice, setOpcode, setLengths, store64]
    simp (disch := decide) only [DisjointRead.read_field]
    exact basePtr
  · dsimp only [publishSlice, setOpcode, setLengths, store64]
    simp (disch := decide) only [DisjointRead.read_field]
    exact view.size
  · dsimp only [publishSlice, setOpcode, setLengths, store64, signed32]
    simp (disch := decide) only [DisjointRead.read_field, readLE_store32]
    rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide), ← BitVec.ofInt_natCast]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  · intro i hi
    have keep (off size : Nat) (fits : off + size ≤ 88) (v : Word) (mem : Memory) :
        storeLE size mem (tok + word off) v (data + word i) = mem (data + word i) :=
      ite_eq_right (Nat.not_lt.mpr (safe.storeField off size fits i hi))
    exact (keep 48 8 (by decide) _ _).trans <| (keep 64 8 (by decide) _ _).trans <|
      (keep 56 8 (by decide) _ _).trans <| (keep 40 8 (by decide) _ _).trans <|
      (keep 28 4 (by decide) _ _).trans (view.contents i hi)

/-- All fields, tables and accessible payload bytes after publication.
This statement is independent of the runtime's barrier flag. -/
theorem slice_fields {before : Memory} {address : Word} {start n : Nat} {op : UInt8}
    (original : ScriptView m tok data bytes pos) (live : LiveTables m slot base hits)
    (capacity : readLE m (tok + 16) 8 = word cap) (clear : readLE m (tok + 72) 8 = 0)
    (safe : OutsideTables tok 88 data bytes.length slot base hits)
    (ord : (readLE m (tok + 32) 4).truncate 32 =
      (readLE before (tok + 32) 4).truncate 32 + 1)
    (full : start + n ≤ bytes.length) (bound : bytes.length < 2 ^ 31)
    (points : 0 < n → address = data + word start) :
    let out := publishSlice m tok (record base op) address start n cap
    let payload := (bytes.drop start).take n
    ScriptView out tok data bytes (start + n) ∧ LiveTables out slot base hits ∧
    readLE out (tok + 16) 8 = word cap ∧ readLE out (tok + 72) 8 = 0 ∧
    (readLE out (tok + 32) 4).truncate 32 = (readLE before (tok + 32) 4).truncate 32 + 1 ∧
    readLE out (tok + 40) 8 = record base op ∧ readLE out (tok + 48) 8 = address ∧
    readLE out (tok + 56) 8 = word payload.length ∧ readLE out (tok + 64) 8 = word (cap - start) ∧
    ∀ (i : Nat) (hi : i < payload.length), out (address + word i) = payload[i].toBitVec := by
  let ptr := record base op
  have view := pushView (cap := cap) original safe.1 ptr address start n (by omega)
  have len : ((bytes.drop start).take n).length = n := by
    rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  have wordRead (heap : Memory) (addr v : Word) :
      readLE (storeLE 8 heap addr v) addr 8 = v := readLE_store64 ..
  refine ⟨view, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have first := live.after (safe.field 28 4 (by decide)) (word (start + n))
    have second := first.after (safe.field 40 8 (by decide)) ptr
    have third := second.after (safe.field 56 8 (by decide)) (word n)
    have fourth := third.after (safe.field 64 8 (by decide)) (word (cap - start))
    exact fourth.after (safe.field 48 8 (by decide)) address
  · dsimp only [publishSlice, setOpcode, setLengths, store64]
    simp (disch := decide) only [DisjointRead.read_field]
    exact capacity
  · dsimp only [publishSlice, setOpcode, setLengths, store64]
    simp (disch := decide) only [DisjointRead.read_field]
    exact clear
  · dsimp only [publishSlice, setOpcode, setLengths, store64]
    simp (disch := decide) only [DisjointRead.read_field]
    exact ord
  · dsimp only [publishSlice, setOpcode, setLengths, store64]
    simp (disch := decide) only [wordRead, DisjointRead.read_field]
  · exact readLE_store64 ..
  · rw [len]
    dsimp only [publishSlice, setOpcode, setLengths, store64]
    simp (disch := decide) only [wordRead, DisjointRead.read_field]
  · dsimp only [publishSlice, setOpcode, setLengths, store64]
    simp (disch := decide) only [wordRead, DisjointRead.read_field]
  · intro i hi
    rw [len] at hi
    have atByte : address + word i = data + word (start + i) := by
      rw [points (by omega), BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    rw [atByte, view.contents (start + i) (by omega), List.getElem_take, List.getElem_drop]

/-- The publication stores install the indicated payload and leave the
original header, all script bytes and the initialized tables intact. -/
theorem slice_result {before : Memory} {address : Word} {start n : Nat} {op : UInt8}
    (input : Input m tok data slot base hits flag bytes pos cap)
    (safe : OutsideTables tok 88 data bytes.length slot base hits)
    (off : DisjointRead tok 88 flag 4)
    (ord : (readLE m (tok + 32) 4).truncate 32 =
      (readLE before (tok + 32) 4).truncate 32 + 1)
    (full : start + n ≤ bytes.length) (bound : bytes.length < 2 ^ 31)
    (points : 0 < n → address = data + word start)
    (parsed : Script.Token.read op (bytes.drop (pos + 1)) =
      some (⟨op, (bytes.drop start).take n⟩, bytes.drop (start + n))) :
    SliceResult before (publishSlice m tok (record base op) address start n cap)
      tok data slot base hits flag bytes pos cap start n op address := by
  obtain ⟨view, live, capacity, clear, result⟩ := slice_fields (op := op)
    input.view input.live input.capacity input.clear safe ord full bound points
  exact ⟨parsed, ⟨view, live, capacity, clear,
    (read_slice off _ _ _ _ _ _).trans input.disabled⟩, result⟩

/-- The publication stores install the indicated payload and leave the
original header, all script bytes and the initialized tables intact. -/
theorem push_result {before : Memory} {start n : Nat} {op : UInt8}
    (input : Input m tok data slot base hits flag bytes pos cap)
    (safe : OutsideTables tok 88 data bytes.length slot base hits)
    (off : DisjointRead tok 88 flag 4)
    (ord : (readLE m (tok + 32) 4).truncate 32 =
      (readLE before (tok + 32) 4).truncate 32 + 1)
    (full : start + n ≤ bytes.length) (bound : bytes.length < 2 ^ 31)
    (parsed : Script.Token.read op (bytes.drop (pos + 1)) =
      some (⟨op, (bytes.drop start).take n⟩, bytes.drop (start + n))) :
    PushResult before (pushMemory m tok (record base op) data start n cap)
      tok data slot base hits flag bytes pos cap start n op :=
  slice_result input safe off ord full bound (fun _ => rfl) parsed

/-- A complete direct push at index pos decodes the payload after its opcode. -/
theorem read_direct_at {op : UInt8} (small : op.toNat ≤ 75)
    (full : op.toNat ≤ bytes.length - (pos + 1)) :
    Script.Token.read op (bytes.drop (pos + 1)) =
      some (⟨op, (bytes.drop (pos + 1)).take op.toNat⟩, bytes.drop (pos + 1 + op.toNat)) := by
  rw [read_direct small, List.length_drop, ite_eq_left full, List.drop_drop]

/-- A receiver spill preserves the incremented ordinal. -/
theorem spill_ordinal {before : Memory} (obj : Apart a tok 88)
    (ord : (readLE m (tok + 32) 4).truncate 32 =
      (readLE before (tok + 32) 4).truncate 32 + 1) :
    (readLE (store64 m a tok) (tok + 32) 4).truncate 32 =
      (readLE before (tok + 32) 4).truncate 32 + 1 := by
  have keep : Apart a (tok + 32) 4 := obj.field 32 4 (by decide)
  rw [read_after_spill _ _ _ _ _ keep, ord]

end BtcLean.Impl.ISA.Tokenizer
