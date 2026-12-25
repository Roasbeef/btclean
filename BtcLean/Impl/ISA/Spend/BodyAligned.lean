import BtcLean.Impl.ISA.Spend.BodyRanges

/-!
  # The alignment and the frame of a Go transaction

  Go loads the header, the tables and the records in whole words, so all of
  them are eight-byte aligned.

  Checked claims:
  * The decoded transaction depends only on the named ranges.
  * The numbers of decoded inputs and outputs are the two length words.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

namespace TxRead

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

/-- Two tables with the same rows are equal. -/
theorem table_congr {α : Type} {read other : Memory → Word → α} {back : Word}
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

end TxRead

end BtcLean.Impl.ISA.Spend
