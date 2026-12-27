import BtcLean.Impl.ISA.Spend.SigningWork

/-!
  # The edited copy is the transaction that the legacy hash signs

  Checked claims:
  * The edited copy decodes to the transaction that the legacy hash signs.
  * Every byte that a walk over the copy reads has the property that the
    routine has shown for its parts.
  * The scripts of the copy fit their capacities.
-/

namespace BtcLean.Impl.ISA.Spend.Signing

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend.TxRead (count entry Spans Full)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {Q : Word → Prop} {m mid heap : Memory} {tx work ptr : Word} {c : Copy}
  {index j q : Nat} {code : Script} {method : UInt8}

private theorem word_small {n : Nat} (lt : n < 2 ^ 64) : (word n).toNat = n := Nat.mod_eq_of_lt lt

/-- The position in the original transaction of an input of the edited copy. -/
def origin (index : Nat) (method : UInt8) (j : Nat) : Nat :=
  if anyoneCanPay method.toUInt32 then index else j

namespace Worked

/-- The number of inputs of the copy. -/
theorem numIn_eq (h : Worked Q m mid heap tx work c index code method ptr) :
    count heap (work + 8) =
      if anyoneCanPay method.toUInt32 then 1 else count m (tx + 8) := by
  have few := h.ins.1
  have eq : count heap (work + 8) = (readLE heap (work + 16) 8).toNat := by
    rw [count, BitVec.add_assoc]
    rfl
  rw [eq, h.lenIn, ← h.numIn]
  split
  · rfl
  exact word_small (by omega)

/-- The number of outputs of the copy. -/
theorem numOut_eq (h : Worked Q m mid heap tx work c index code method ptr) :
    count heap (work + 32) =
      if isNone method.toUInt32 then 0 else
        if isSingle method.toUInt32 then index + 1 else count m (tx + 32) := by
  have few := h.outs.1
  have eq : count heap (work + 32) = (readLE heap (work + 40) 8).toNat := by
    rw [count, BitVec.add_assoc]
    rfl
  have regular := h.regular
  rw [eq, h.lenOut, ← h.numOut]
  refine word_small ?_
  rw [keptOutputs]
  split
  · decide
  split
  · rename_i single
    have : index < c.numOut := Nat.lt_of_not_ge fun h => regular ⟨single, h⟩
    omega
  omega

/-- An input of the copy comes from an input of the original. -/
theorem origin_lt (h : Worked Q m mid heap tx work c index code method ptr)
    (lt : j < count heap (work + 8)) : origin index method j < c.numIn := by
  rw [h.numIn_eq, ← h.numIn] at lt
  unfold origin
  split
  · exact h.valid
  rename_i no
  rwa [ite_eq_right no] at lt

/-- The record of an input of the copy. -/
theorem entry_in (h : Worked Q m mid heap tx work c index code method ptr)
    (lt : j < count heap (work + 8)) :
    entry heap (work + 8) j = c.input (origin index method j) := by
  refine Eq.trans ?_ (h.slotsIn _ (h.origin_lt lt))
  rw [h.numIn_eq] at lt
  rw [TxRead.entry, h.firstIn]
  unfold origin
  split at lt
  · rename_i one
    obtain rfl : j = 0 := by omega
    rw [ite_eq_left one, ite_eq_left one]
    exact congrArg (readLE heap · 8) (BitVec.add_zero _)
  rename_i no
  rw [ite_eq_right no, ite_eq_right no]

/-- The copy keeps outputs of the original. -/
theorem numOut_le (h : Worked Q m mid heap tx work c index code method ptr)
    (lt : j < count heap (work + 32)) : j < c.numOut := by
  rw [h.numOut_eq, ← h.numOut] at lt
  have regular := h.regular
  split at lt
  · omega
  split at lt
  · rename_i single
    have : index < c.numOut := Nat.lt_of_not_ge fun h => regular ⟨single, h⟩
    omega
  exact lt

/-- The record of an output of the copy. -/
theorem entry_out (h : Worked Q m mid heap tx work c index code method ptr)
    (lt : j < count heap (work + 32)) : entry heap (work + 32) j = c.output j := by
  refine Eq.trans ?_ (h.slotsOut _ (h.numOut_le lt))
  rw [TxRead.entry, h.firstOut]

end Worked

/-- Bytes that agree decode to the same field. -/
private theorem read_through {row src : Word} {width off n : Nat}
    (same : ∀ i < width, heap (row + word i) = m (src + word i)) (fits : off + n ≤ width) :
    readLE heap (row + BitVec.ofNat 64 off) n = readLE m (src + BitVec.ofNat 64 off) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (by omega), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      show heap (row + BitVec.ofNat 64 (off + n)) = m (src + BitVec.ofNat 64 (off + n)) from
        same _ (by omega)]

private theorem argument_through {row src : Word} {width : Nat}
    (same : ∀ i < width, heap (row + word i) = m (src + word i)) {n : Word}
    (fits : n.toNat ≤ width) : ShaReply.argument heap row n = ShaReply.argument m src n := by
  unfold ShaReply.argument
  congr 1
  funext i
  rw [same _ (by omega)]

/-- A slice of length zero is empty. -/
private theorem empty_slice {a : Word} (len : readLE heap (a + 8) 8 = 0) :
    TxRead.script heap a = emptyScript := by
  refine congrArg Script.mk (Subtype.ext ?_)
  change TxRead.slice heap a = []
  rw [TxRead.slice, len]
  rfl

private theorem empty_span {P : Word → Prop} {a : Word} : Span P a 0 :=
  ⟨a.isLt.le, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- An input record holds the edited input. -/
private theorem row_in (h : Worked Q m mid heap tx work c index code method ptr)
    (lt : q < c.numIn) : TxRead.input heap (c.input q) =
      LegacyInputs.replace code index method.toUInt32 q
        (TxRead.input m (entry m (tx + 8) q)) := by
  have row := h.rows.input q lt
  have copied := h.input q lt
  have small := h.script.1
  have point (i : Nat) (hi : i < 40) : heap (c.input q + word i) =
      m (entry m (tx + 8) q + word i) := (row.outpoint i hi).trans (copied i (by omega))
  have vout := read_through (off := 32) (n := 4) point (by decide)
  have seq := read_through (off := 88) (n := 4) copied (by decide)
  have script : TxRead.script heap (c.input q + 40) =
      if q == index then code else emptyScript := by
    have at_ := row.ptr
    have len := row.len
    by_cases same : q = index
    · rw [ite_eq_left same] at at_ len
      rw [ite_eq_left (beq_iff_eq.mpr same)]
      refine congrArg Script.mk (Subtype.ext ?_)
      refine TxRead.readSlice at_ ?_ code.code.property h.bytes
      rw [BitVec.add_assoc]
      exact len
    rw [ite_eq_right same] at len
    rw [ite_eq_right (by simpa using same)]
    exact empty_slice (by rw [BitVec.add_assoc]; exact len)
  unfold TxRead.input LegacyInputs.replace
  rw [script, show readLE heap (c.input q + 32) 4 = _ from vout, row.sequence,
    show readLE mid (c.input q + 88) 4 = _ from seq]
  simp only [TxIn.mk.injEq]
  refine ⟨congrArg (fun id => (⟨id, _⟩ : OutPoint))
    (Subtype.ext (argument_through point (by decide))), trivial, ?_⟩
  rw [show (q == index) = decide (q = index) from rfl, Bool.and_comm]
  split <;> rfl

/-- An output record is blank or a copy. -/
private theorem out_cases (h : Worked Q m mid heap tx work c index code method ptr)
    (lt : j < count heap (work + 32)) :
    ((isSingle method.toUInt32 = true ∧ j < index) ∧
      readLE heap (c.output j) 8 = -1 ∧ readLE heap (c.output j + 16) 8 = 0 ∧
        readLE heap (c.output j + 24) 8 = 0) ∨
    (¬(isSingle method.toUInt32 = true ∧ j < index) ∧
      ∀ i < 32, heap (c.output j + word i) = m (entry m (tx + 32) j + word i)) := by
  have old := h.numOut_le lt
  have row := h.rows.output j old
  have none : isNone method.toUInt32 = false := by
    rw [h.numOut_eq] at lt
    by_contra yes
    rw [ite_eq_left (by simpa using yes)] at lt
    omega
  rw [none] at row
  by_cases blank : isSingle method.toUInt32 = true ∧ j < index
  · obtain ⟨value, _, len, cap⟩ := row.blank (by simp [blank])
    exact .inl ⟨blank, value, len, cap⟩
  exact .inr ⟨blank, fun i hi =>
    (row.same (by simpa using blank) i hi).trans (h.output j old i hi)⟩

/-- An output record holds the edited output. -/
private theorem row_out (h : Worked Q m mid heap tx work c index code method ptr)
    (lt : j < count heap (work + 32)) : TxRead.output heap (c.output j) =
      if isSingle method.toUInt32 ∧ j < index then blankOutput else
        TxRead.output m (entry m (tx + 32) j) := by
  have old := h.numOut_le lt
  rcases out_cases h lt with ⟨blank, value, len, -⟩ | ⟨blank, through⟩
  · rw [ite_eq_left blank, TxRead.output, value,
      empty_slice (by rw [BitVec.add_assoc]; exact len)]
    rfl
  have value := read_through (off := 0) (n := 8) through (by decide)
  have ptr := read_through (off := 8) (n := 8) through (by decide)
  have len := read_through (off := 16) (n := 8) through (by decide)
  rw [BitVec.add_zero, BitVec.add_zero] at value
  rw [ite_eq_right blank, TxRead.output, TxRead.output, value]
  refine congrArg (TxOut.mk _) (congrArg Script.mk (Subtype.ext ?_))
  change TxRead.slice heap (c.output j + 8) = TxRead.slice m (entry m (tx + 32) j + 8)
  rw [TxRead.slice, TxRead.slice, BitVec.add_assoc, BitVec.add_assoc]
  rw [show readLE heap (c.output j + 8) 8 = _ from ptr,
    show readLE heap (c.output j + (8 + 8)) 8 = _ from len]
  unfold ShaReply.argument
  congr 1
  funext i
  refine congrArg UInt8.ofBitVec (h.same j old _ ?_)
  have small := i.isLt
  rwa [count, BitVec.add_assoc]

namespace Worked

private theorem edited (h : Worked Q m mid heap tx work c index code method ptr) :
    TxRead.Edited m heap tx work index code method.toUInt32 where
  version := h.version
  lockTime := h.lockTime
  numIn := h.numIn_eq
  numOut := h.numOut_eq
  input j hj := by
    rw [h.entry_in hj]
    exact row_in h (h.origin_lt hj)
  output j hj := by
    rw [h.entry_out hj]
    exact row_out h hj

/-- The edited copy decodes to the transaction that the legacy hash signs. -/
theorem body (h : Worked Q m mid heap tx work c index code method ptr) :
    TxRead.body heap work =
      LegacySigning.modified (TxRead.body m tx) index code method.toUInt32 :=
  h.edited.body (h.numIn ▸ h.valid) (h.numOut ▸ h.regular)

private theorem lock_span (h : Worked Q m mid heap tx work c index code method ptr)
    (hj : j < count heap (work + 32)) :
    Span Q (readLE heap (c.output j + 8) 8) (count heap (c.output j + 8)) := by
  have at_ : count heap (c.output j + 8) = (readLE heap (c.output j + 16) 8).toNat := by
    rw [count, BitVec.add_assoc]
    rfl
  rcases out_cases h hj with ⟨_, _, len, cap⟩ | ⟨_, through⟩
  · rw [at_, len]
    exact empty_span
  have ptr : readLE heap (c.output j + 8) 8 = readLE m (entry m (tx + 32) j + 8) 8 :=
    read_through (off := 8) (n := 8) through (by decide)
  have len : readLE heap (c.output j + 16) 8 = readLE m (entry m (tx + 32) j + 16) 8 :=
    read_through (off := 16) (n := 8) through (by decide)
  have size : count m (entry m (tx + 32) j + 8) =
      (readLE m (entry m (tx + 32) j + 16) 8).toNat := by
    rw [count, BitVec.add_assoc]
    rfl
  have span := h.lock j (h.numOut_le hj)
  rwa [size, ← len, ← at_, ← ptr] at span

private theorem unlock_span (h : Worked Q m mid heap tx work c index code method ptr)
    (lt : q < c.numIn) :
    Span Q (readLE heap (c.input q + 40) 8) (count heap (c.input q + 40)) := by
  have row := h.rows.input _ lt
  have at_ : count heap (c.input q + 40) = (readLE heap (c.input q + 48) 8).toNat := by
    rw [count, BitVec.add_assoc]
    rfl
  rw [at_, row.len, row.ptr]
  split
  · rw [word_small code.code.property]
    exact h.script
  exact empty_span

/-- Every byte that a walk over the copy reads has the property. -/
theorem spans (h : Worked Q m mid heap tx work c index code method ptr) :
    Spans Q heap work := by
  have valid := h.valid
  refine ⟨h.header, ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [h.numIn_eq, h.firstIn, ← h.numIn]
    split
    · exact h.ins.field _ 8 (by omega)
    exact h.ins
  · rw [h.firstOut]
    have fewer : count heap (work + 32) ≤ c.numOut := by
      by_contra! more
      exact absurd (h.numOut_le more) (Nat.lt_irrefl _)
    have wide := h.outs.1
    exact ⟨by omega, fun i hi => h.outs.2 i (by omega)⟩
  · rw [h.entry_in hj]
    exact row_span h.inRow (h.origin_lt hj)
  · rw [h.entry_out hj]
    exact row_span h.outRow (h.numOut_le hj)
  · rw [h.entry_in hj]
    exact h.unlock_span (h.origin_lt hj)
  rw [h.entry_out hj]
  exact h.lock_span hj

/-- The scripts of the copy fit their capacities. -/
theorem full (h : Worked Q m mid heap tx work c index code method ptr) (before : Full m tx) :
    Full heap work := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [h.entry_in hj, count, BitVec.add_assoc]
    exact (h.rows.input _ (h.origin_lt hj)).full
  rw [h.entry_out hj, count, BitVec.add_assoc]
  rcases out_cases h hj with ⟨_, _, len, cap⟩ | ⟨_, through⟩
  · rw [show readLE heap (c.output j + (8 + 8)) 8 = 0 from len]
    rw [cap]
    exact ⟨Nat.zero_le _, by decide⟩
  rw [show readLE heap (c.output j + (8 + 8)) 8 = _ from
      read_through (off := 16) (n := 8) through (by decide),
    show readLE heap (c.output j + 24) 8 = _ from
      read_through (off := 24) (n := 8) through (by decide)]
  have full := before.lock j (h.numOut ▸ h.numOut_le hj)
  rwa [count, BitVec.add_assoc] at full

end Worked

end BtcLean.Impl.ISA.Spend.Signing
