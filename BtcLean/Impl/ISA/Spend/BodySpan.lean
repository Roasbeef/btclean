import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.Spend.LegacySigning
import BtcLean.Impl.ISA.Spend.TxRead

/-!
  # The bytes of a Go transaction and its signing copy

  Go code reaches the inputs and outputs of a transaction through two tables
  of pointers. This module names every byte range on the way, at arbitrary
  addresses. It also states which reads of the edited copy give the
  transaction that a legacy signature hash serializes. Both 64-bit targets
  use the same layout.

  Checked claims:
  * The decoded transaction depends only on the named ranges.
  * If the rows and the header of the copy hold the edited fields, the copy
    decodes to the modified transaction of the legacy signature hash.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

namespace TxRead

/-- The length word of a Go slice header. -/
def count (m : Memory) (base : Word) : Nat := (readLE m (base + 8) 8).toNat

/-- One entry of the pointer table that a slice header describes. -/
def entry (m : Memory) (base : Word) (j : Nat) : Word :=
  readLE m (readLE m base 8 + word (8 * j)) 8

/-- Every byte that a walk over the transaction reads has this property. -/
structure Spans (P : Word → Prop) (m : Memory) (base : Word) : Prop where
  /-- The eight header words. -/
  header : Span P base 64
  /-- The table of input pointers. -/
  ins : Span P (readLE m (base + 8) 8) (8 * count m (base + 8))
  /-- The table of output pointers. -/
  outs : Span P (readLE m (base + 32) 8) (8 * count m (base + 32))
  /-- The input records. -/
  input : ∀ j < count m (base + 8), Span P (entry m (base + 8) j) 96
  /-- The output records. -/
  output : ∀ j < count m (base + 32), Span P (entry m (base + 32) j) 32
  /-- The unlocking scripts. -/
  unlock : ∀ j < count m (base + 8),
    Span P (readLE m (entry m (base + 8) j + 40) 8) (count m (entry m (base + 8) j + 40))
  /-- The locking scripts. -/
  lock : ∀ j < count m (base + 32),
    Span P (readLE m (entry m (base + 32) j + 8) 8) (count m (entry m (base + 32) j + 8))

/-- The header, the tables and the records are eight-byte aligned. -/
structure Aligned (m : Memory) (base : Word) : Prop where
  /-- The header. -/
  header : base.toNat % 8 = 0
  /-- The table of input pointers. -/
  ins : (readLE m (base + 8) 8).toNat % 8 = 0
  /-- The table of output pointers. -/
  outs : (readLE m (base + 32) 8).toNat % 8 = 0
  /-- The input records. -/
  input : ∀ j < count m (base + 8), (entry m (base + 8) j).toNat % 8 = 0
  /-- The output records. -/
  output : ∀ j < count m (base + 32), (entry m (base + 32) j).toNat % 8 = 0

variable {P : Word → Prop} {m heap : Memory} {base row : Word}

/-- A decoded table has as many entries as the length word says. -/
theorem table_length {α : Type} {read : Memory → Word → α} :
    (table m base read).val.length = count m base := List.length_ofFn

/-- A decoded table holds the record at each entry. -/
theorem table_get {α : Type} {read : Memory → Word → α} {j : Nat}
    (lt : j < (table m base read).val.length) :
    (table m base read).val[j] = read m (entry m base j) := List.getElem_ofFn ..

private theorem table_congr {α : Type} {read other : Memory → Word → α} {back : Word}
    (size : count heap back = count m base)
    (rows : ∀ j < count m base, other heap (entry heap back j) = read m (entry m base j)) :
    table heap back other = table m base read := by
  apply Subtype.ext
  apply List.ext_getElem
  · rw [table_length, table_length, size]
  intro j _ hj
  rw [table_get, table_get]
  exact rows j (table_length (read := read) ▸ hj)

/-- A record field keeps its value if the bytes of the record do. -/
theorem Spans.keep {n : Nat} (same : ∀ x, P x → heap x = m x) (span : Span P base n) :
    readLE heap base n = readLE m base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih ⟨by have := span.1; omega, fun i hi => span.2 i (by omega)⟩]
    exact congrArg (fun b : BitVec 8 => readLE m base n ||| (b.zeroExtend 64 <<< (8 * n)))
      (same _ (span.2 n (Nat.lt_succ_self n)))

/-- A script keeps its value if its header and its bytes do. -/
theorem script_kept (same : ∀ x, P x → heap x = m x) (header : Span P base 16)
    (bytes : Span P (readLE m base 8) (count m base)) : script heap base = script m base := by
  have ptr := Spans.keep same (by simpa using header.field 0 8 (by decide))
  have len := Spans.keep same (header.field 8 8 (by decide))
  refine congrArg Script.mk (Subtype.ext ?_)
  change slice heap base = slice m base
  rw [slice, slice, ptr, show readLE heap (base + 8) 8 = readLE m (base + 8) 8 from len]
  unfold ShaReply.argument
  congr 1
  funext j
  rw [show heap (readLE m base 8 + word j.val) = _ from same _ (bytes.2 _ j.isLt)]

/-- An output keeps its value if its record and its script do. -/
theorem output_kept (same : ∀ x, P x → heap x = m x) (record : Span P row 32)
    (bytes : Span P (readLE m (row + 8) 8) (count m (row + 8))) :
    output heap row = output m row := by
  have same_script := script_kept same (record.field 8 16 (by decide)) bytes
  change script heap (row + 8) = script m (row + 8) at same_script
  rw [output, output, Spans.keep same (by simpa using record.field 0 8 (by decide)), same_script]

/-- An input keeps its value if its record and its script do. -/
theorem input_kept (same : ∀ x, P x → heap x = m x) (record : Span P row 96)
    (bytes : Span P (readLE m (row + 40) 8) (count m (row + 40))) :
    input heap row = input m row := by
  have id : ShaReply.argument heap row 32 = ShaReply.argument m row 32 := by
    unfold ShaReply.argument
    congr 1
    funext j
    rw [show heap (row + word j.val) = _ from same _ (record.2 _ (j.isLt.trans (by decide)))]
  have vout := Spans.keep same (record.field 32 4 (by decide))
  have seq := Spans.keep same (record.field 88 4 (by decide))
  have same_script := script_kept same (record.field 40 16 (by decide)) bytes
  change script heap (row + 40) = script m (row + 40) at same_script
  unfold input
  rw [show readLE heap (row + 32) 4 = readLE m (row + 32) 4 from vout,
    show readLE heap (row + 88) 4 = readLE m (row + 88) 4 from seq, same_script]
  exact congrArg (fun hash => TxIn.mk ⟨hash, _⟩ _ _) (Subtype.ext id)

private theorem header_kept (same : ∀ x, P x → heap x = m x) (span : Spans P m base) :
    readLE heap (base + 8) 8 = readLE m (base + 8) 8 ∧
    count heap (base + 8) = count m (base + 8) ∧
    readLE heap (base + 32) 8 = readLE m (base + 32) 8 ∧
    count heap (base + 32) = count m (base + 32) := by
  have field (off : Nat) (fits : off + 8 ≤ 64) := Spans.keep same (span.header.field off 8 fits)
  refine ⟨field 8 (by decide), ?_, field 32 (by decide), ?_⟩
  · rw [count, count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (field 16 (by decide))
  rw [count, count, BitVec.add_assoc]
  exact congrArg BitVec.toNat (field 40 (by decide))

private theorem entry_kept (same : ∀ x, P x → heap x = m x)
    (ptr : readLE heap base 8 = readLE m base 8)
    (span : Span P (readLE m base 8) (8 * count m base)) {j : Nat} (lt : j < count m base) :
    entry heap base j = entry m base j := by
  rw [entry, entry, ptr]
  exact Spans.keep same (span.field (8 * j) 8 (by omega))

private theorem slice_kept (same : ∀ x, P x → heap x = m x) (header : Span P base 16) :
    readLE heap base 8 = readLE m base 8 ∧ count heap base = count m base :=
  ⟨Spans.keep same (by simpa using header.field 0 8 (by decide)),
    congrArg BitVec.toNat (Spans.keep same (header.field 8 8 (by decide)))⟩

/-- The named ranges stay the same if their bytes do. -/
theorem Spans.kept (same : ∀ x, P x → heap x = m x) (span : Spans P m base) :
    Spans P heap base := by
  obtain ⟨ip, ic, op, oc⟩ := header_kept same span
  have ins {j : Nat} (lt : j < count m (base + 8)) := entry_kept same ip span.ins lt
  have outs {j : Nat} (lt : j < count m (base + 32)) := entry_kept same op span.outs lt
  refine ⟨span.header, by rw [ip, ic]; exact span.ins, by rw [op, oc]; exact span.outs,
    ?_, ?_, ?_, ?_⟩
  all_goals
    intro j hj
    first | rw [ic] at hj | rw [oc] at hj
  · rw [ins hj]; exact span.input j hj
  · rw [outs hj]; exact span.output j hj
  · obtain ⟨ptr, len⟩ := slice_kept same ((span.input j hj).field 40 16 (by decide))
    rw [ins hj, show readLE heap (entry m (base + 8) j + 40) 8 = _ from ptr,
      show count heap (entry m (base + 8) j + 40) = _ from len]
    exact span.unlock j hj
  obtain ⟨ptr, len⟩ := slice_kept same ((span.output j hj).field 8 16 (by decide))
  rw [outs hj, show readLE heap (entry m (base + 32) j + 8) 8 = _ from ptr,
    show count heap (entry m (base + 32) j + 8) = _ from len]
  exact span.lock j hj

/-- The decoded transaction depends only on the named ranges. -/
theorem Spans.body (same : ∀ x, P x → heap x = m x) (span : Spans P m base) :
    body heap base = body m base := by
  obtain ⟨ip, ic, op, oc⟩ := header_kept same span
  have ins : table heap (base + 8) TxRead.input = table m (base + 8) TxRead.input :=
    table_congr ic fun j hj => by
      rw [entry_kept same ip span.ins hj]
      exact input_kept same (span.input j hj) (span.unlock j hj)
  have outs : table heap (base + 32) TxRead.output = table m (base + 32) TxRead.output :=
    table_congr oc fun j hj => by
      rw [entry_kept same op span.outs hj]
      exact output_kept same (span.output j hj) (span.lock j hj)
  unfold TxRead.body
  rw [ins, outs, Spans.keep same (by simpa using span.header.field 0 8 (by decide)),
    show readLE heap (base + 56) 8 = readLE m (base + 56) 8 from
      Spans.keep same (span.header.field 56 8 (by decide))]

/-- The number of decoded inputs is the length word. -/
theorem body_inputs : (body m base).inputs.val.length = count m (base + 8) := List.length_ofFn

/-- The number of decoded outputs is the length word. -/
theorem body_outputs : (body m base).outputs.val.length = count m (base + 32) := List.length_ofFn

/-- The reads of the edited copy that the legacy signature hash needs. -/
structure Edited (m heap : Memory) (tx work : Word) (index : Nat) (code : Script)
    (hashType : UInt32) : Prop where
  /-- The version is copied. -/
  version : (readLE heap work 8).truncate 32 = (readLE m tx 8).truncate 32
  /-- The lock time is copied. -/
  lockTime : (readLE heap (work + 56) 8).truncate 32 = (readLE m (tx + 56) 8).truncate 32
  /-- ANYONECANPAY keeps one input. -/
  numIn : count heap (work + 8) = if anyoneCanPay hashType then 1 else count m (tx + 8)
  /-- NONE keeps no output, and SINGLE keeps those up to the index. -/
  numOut : count heap (work + 32) = if isNone hashType then 0 else
    if isSingle hashType then index + 1 else count m (tx + 32)
  /-- Each input holds the edited record of its original position. -/
  input : ∀ j < count heap (work + 8),
    TxRead.input heap (entry heap (work + 8) j) =
      LegacyInputs.replace code index hashType (if anyoneCanPay hashType then index else j)
        (TxRead.input m (entry m (tx + 8) (if anyoneCanPay hashType then index else j)))
  /-- Each output holds the edited record of its original position. -/
  output : ∀ j < count heap (work + 32),
    TxRead.output heap (entry heap (work + 32) j) =
      if isSingle hashType ∧ j < index then blankOutput else
        TxRead.output m (entry m (tx + 32) j)

variable {tx work : Word} {index : Nat} {code : Script} {hashType : UInt32}

/-- The edited copy decodes to the transaction that the legacy hash signs. -/
theorem Edited.body (e : Edited m heap tx work index code hashType)
    (valid : index < count m (tx + 8))
    (regular : ¬(isSingle hashType ∧ count m (tx + 32) ≤ index)) :
    TxRead.body heap work = LegacySigning.modified (TxRead.body m tx) index code hashType := by
  have ins : table heap (work + 8) TxRead.input =
      LegacyInputs.signing code index hashType (TxRead.body m tx).inputs := by
    apply Subtype.ext
    by_cases one : anyoneCanPay hashType = true
    · have size := e.numIn
      rw [ite_eq_left one] at size
      have at_ := e.input 0 (by omega)
      rw [ite_eq_left one, LegacyInputs.selected] at at_
      rw [LegacyInputs.signing_single one (by rw [body_inputs]; exact valid)]
      apply List.ext_getElem
      · rw [table_length, size, List.length_singleton]
      intro j hj hk
      obtain rfl : j = 0 := by simpa using hk
      rw [table_get, List.getElem_singleton, at_]
      exact congrArg (fun x : TxIn => { x with scriptSig := code }) (table_get _).symm
    have size := e.numIn
    rw [ite_eq_right one] at size
    simp only [LegacyInputs.signing, one, Bool.false_eq_true, ↓reduceIte, LegacyInputs.patched_eq]
    apply List.ext_getElem
    · rw [List.length_mapIdx, body_inputs, table_length, size]
    intro j hj hk
    have at_ := e.input j (table_length (read := TxRead.input) ▸ hj)
    simp only [ite_eq_right one] at at_
    rw [table_get, List.getElem_mapIdx, at_]
    exact congrArg _ (table_get _).symm
  have outs : table heap (work + 32) TxRead.output =
      LegacyOutputs.signing index hashType (TxRead.body m tx).outputs := by
    apply Subtype.ext
    have size := e.numOut
    by_cases none : isNone hashType = true
    · rw [ite_eq_left none] at size
      simp only [LegacyOutputs.signing, none, ↓reduceIte]
      exact List.length_eq_zero_iff.mp (table_length.trans size)
    rw [ite_eq_right none] at size
    by_cases single : isSingle hashType = true
    · have below : index < count m (tx + 32) := Nat.lt_of_not_ge fun h => regular ⟨single, h⟩
      rw [ite_eq_left single] at size
      simp only [LegacyOutputs.signing, none, single, Bool.false_eq_true, ↓reduceIte,
        LegacyOutputs.selected]
      apply List.ext_getElem
      · rw [table_length, size, List.length_mapIdx, List.length_take, body_outputs]
        omega
      intro j hj hk
      have at_ := e.output j (table_length (read := TxRead.output) ▸ hj)
      rw [table_get, List.getElem_mapIdx, List.getElem_take, at_]
      by_cases early : j < index
      · rw [ite_eq_left ⟨single, early⟩, ite_eq_left early]
      rw [ite_eq_right (fun h => early h.2), ite_eq_right early]
      exact (table_get _).symm
    rw [ite_eq_right single] at size
    simp only [LegacyOutputs.signing, none, single, Bool.false_eq_true, ↓reduceIte]
    apply List.ext_getElem
    · rw [table_length, size, body_outputs]
    intro j hj hk
    have at_ := e.output j (table_length (read := TxRead.output) ▸ hj)
    rw [table_get, at_, ite_eq_right (fun h => single h.1)]
    exact (table_get _).symm
  unfold LegacySigning.modified
  rw [← ins, ← outs]
  simp only [TxRead.body, e.version, e.lockTime]

end TxRead

end BtcLean.Impl.ISA.Spend
