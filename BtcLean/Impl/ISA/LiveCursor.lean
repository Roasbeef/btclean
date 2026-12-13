import BtcLean.Impl.ISA.ProtectedInput
import BtcLean.Impl.ISA.Outcome

/-!
  # Reading a token across an enabled Go write barrier

  The caller keeps the tokenizer, script and opcode metadata live
  across either reservation. The buffer itself can be recycled.

  Checked claims:
  * The entry and receiver spills retain the live cursor.
  * A protected record includes the width reloaded by a direct push.
  * The final fields and bytes describe the entire parsed token and
    the exact remaining suffix after a width-one read or a push.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script

/-- Script, table and live runtime fields read on the payload path. -/
structure LiveCursor (m : Memory) (tok data slot base hits flag : Word) (bytes : List UInt8)
    (pos cap : Nat) : Prop where
  /-- The receiver points to this script at the stated cursor. -/
  view : ScriptView m tok data bytes pos
  /-- The initialized opcode and success tables are readable. -/
  live : LiveTables m slot base hits
  /-- The slice header carries the original capacity. -/
  capacity : readLE m (tok + 16) 8 = word cap
  /-- The error interface has no dynamic type. -/
  clear : readLE m (tok + 72) 8 = 0
  /-- The write barrier is enabled for this call. -/
  enabled : readLE m flag 4 ≠ 0

variable {m before out : Memory} {tok data slot base hits flag a : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {guard : Word → Prop} {op : UInt8} {token : Token}

/-- Saving a register in a disjoint stack slot preserves all inputs. -/
theorem LiveCursor.spill (h : LiveCursor m tok data slot base hits flag bytes pos cap)
    (safe : StackSlot a tok data slot base hits flag bytes.length) (v : Word) :
    LiveCursor (store64 m a v) tok data slot base hits flag bytes pos cap := by
  obtain ⟨obj, outside, barrier⟩ := safe
  have header : Apart a tok 32 := fun i hi => obj i (by omega)
  exact ⟨view_after h.view header outside.1 v, h.live.after outside v,
    ((obj.field 16 8 (by decide)).read_store m v).trans h.capacity,
    ((obj.field 72 8 (by decide)).read_store m v).trans h.clear,
    fun eq => h.enabled ((barrier.read_store m v).symm.trans eq)⟩

/-- The initial frame spill and ordinal increment leave the inputs available
for the bounds check. -/
theorem LiveCursor.advanced (h : LiveCursor m tok data slot base hits flag bytes pos cap)
    (stack : StackSlot a tok data slot base hits flag bytes.length)
    (safe : OutsideTables tok 88 data bytes.length slot base hits)
    (off : DisjointRead tok 88 flag 4) (saved ordinal : Word) :
    LiveCursor (storeLE 4 (store64 m a saved) (tok + 32) ordinal) tok data slot base hits flag
      bytes pos cap := by
  have next := h.spill stack saved
  have vals := after_advance h.view h.live stack.1 stack.2.1 safe saved ordinal
  refine ⟨vals.1, vals.2, ?_, ?_, fun eq =>
    next.enabled (((off.storeField 32 4 (by decide)).read_store _ _).symm.trans eq)⟩
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact next.capacity
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact next.clear

/-- Each protected table includes the entire width field of any opcode. -/
theorem ProtectedInput.width {len : Nat}
    (input : ProtectedInput guard tok data slot base hits len) (op : UInt8) :
    Span guard (record base op + 24) 8 := by
  have small := op.toNat_lt
  have eq : op.toBitVec.zeroExtend 64 = word op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [word]
  have row : Span guard (record base op) 32 := by
    have h := input.records.field (op.toNat * 32) 32 (by omega)
    rw [record, eq, word]
    rw [BitVec.ofNat_mul] at h
    exact h
  exact row.field 24 8 (by decide)

/-- The new cursor describes the exact unread suffix and the stored data
pointer gives access to all bytes in the parsed token. -/
def Emitted (before after : Memory) (tok data slot base hits flag : Word)
    (bytes : List UInt8) (pos cap : Nat) (token : Token) (rest : List UInt8) : Prop :=
  let next := bytes.length - rest.length
  pos < next ∧ rest = bytes.drop next ∧
  LiveCursor after tok data slot base hits flag bytes next cap ∧
  (readLE after (tok + 32) 4).truncate 32 = (readLE before (tok + 32) 4).truncate 32 + 1 ∧
  readLE after (tok + 40) 8 = record base token.opcode ∧
  readLE after (tok + 56) 8 = word token.data.length ∧
  ∀ (i : Nat) (hi : i < token.data.length),
    after (readLE after (tok + 48) 8 + word i) = token.data[i].toBitVec

/-- A width-one token advances by one byte and carries no payload. -/
theorem emitted_one (lt : pos < bytes.length)
    (parsed : Token.read op (bytes.drop (pos + 1)) = some (token, rest))
    (capacity : readLE out (tok + 16) 8 = word cap) (enabled : readLE out flag 4 ≠ 0)
    (result : OneResult before out tok data slot base hits bytes pos op) :
    Emitted before out tok data slot base hits flag bytes pos cap token rest := by
  obtain ⟨read, view, live, ord, ptr, _, len, _, clear⟩ := result
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans parsed))
  have next : bytes.length - (bytes.drop (pos + 1)).length = pos + 1 := by
    rw [List.length_drop]
    omega
  unfold Emitted
  rw [next]
  exact ⟨by omega, rfl, ⟨view, live, capacity, clear, enabled⟩, ord, ptr, len,
    fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

/-- Agreement on the receiver, live tables, script and flag transports a
complete slice publication across the two reservation calls. -/
theorem emitted_slice {address : Word} {start n : Nat}
    (input : LiveCursor m tok data slot base hits flag bytes pos cap)
    (safe : OutsideTables tok 88 data bytes.length slot base hits)
    (outside : DisjointRead tok 88 flag 4)
    (ord : (readLE m (tok + 32) 4).truncate 32 =
      (readLE before (tok + 32) 4).truncate 32 + 1)
    (skip : pos < start) (full : start + n ≤ bytes.length) (bound : bytes.length < 2 ^ 31)
    (points : 0 < n → address = data + word start)
    (read : Token.read op (bytes.drop (pos + 1)) =
      some (⟨op, (bytes.drop start).take n⟩, bytes.drop (start + n)))
    (parsed : Token.read op (bytes.drop (pos + 1)) = some (token, rest))
    (live : ProtectedInput guard tok data slot base hits bytes.length)
    (flagLive : Span guard flag 4)
    (same : SameReceiver tok (publishSlice m tok (record base op) address start n cap) out)
    (keep : Keeps guard (publishSlice m tok (record base op) address start n cap) out) :
    Emitted before out tok data slot base hits flag bytes pos cap token rest := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans parsed))
  have next : bytes.length - (bytes.drop (start + n)).length = start + n := by
    rw [List.length_drop]
    omega
  unfold Emitted
  rw [next]
  obtain ⟨view, tables, capacity, clear, ordinal, ptr, addr, len, _, _⟩ :=
    slice_fields (op := op) input.view input.live input.capacity input.clear safe ord
      full bound points
  have onFlag : readLE out flag 4 ≠ 0 := by
    rw [keep.read flagLive, read_slice outside]
    exact input.enabled
  refine ⟨by omega, rfl, ⟨live.view keep view, live.tables keep tables,
    (same 16 8 (by decide)).trans capacity, (same 72 8 (by decide)).trans clear, onFlag⟩,
    (congrArg (BitVec.truncate 32) (same 32 4 (by decide))).trans ordinal,
    (same 40 8 (by decide)).trans ptr, (same 56 8 (by decide)).trans len, ?_⟩
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  have dataPtr := (same 48 8 (by decide)).trans addr
  have atByte : address + word i = data + word (start + i) := by
    rw [points (by omega), BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  erw [dataPtr, atByte, (live.view keep view).contents (start + i) (by omega),
    List.getElem_take, List.getElem_drop]

end BtcLean.Impl.ISA.Tokenizer
