import BtcLean.Impl.ISA.Spend.BodySized

/-!
  # A Go transaction whose eight header words are copied

  btcd's engine holds its transaction by value. The assignment copies the eight
  header words. Both headers then share the tables, the records and the scripts.

  Checked claims:
  * The copy decodes to the same transaction.
  * The ranges, the alignment and the sizes of the original hold for the copy.
-/

namespace BtcLean.Impl.ISA.Spend.TxRead

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Serialize

variable {P : Word → Prop} {m : Memory} {base copy : Word}

/-- Both headers hold the same eight words. -/
def SameHeader (m : Memory) (base copy : Word) : Prop :=
  ∀ k : Fin 8, readLE m (copy + BitVec.ofNat 64 (8 * k.val)) 8 =
    readLE m (base + BitVec.ofNat 64 (8 * k.val)) 8

private theorem slices (same : SameHeader m base copy) :
    (readLE m (copy + 8) 8 = readLE m (base + 8) 8 ∧
      readLE m (copy + 8 + 8) 8 = readLE m (base + 8 + 8) 8) ∧
    readLE m (copy + 32) 8 = readLE m (base + 32) 8 ∧
      readLE m (copy + 32 + 8) 8 = readLE m (base + 32 + 8) 8 := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨⟨same 1, same 2⟩, same 4, same 5⟩

private theorem table_moved {α : Type} {read : Memory → Word → α} {a b : Word}
    (ptr : readLE m b 8 = readLE m a 8) (len : readLE m (b + 8) 8 = readLE m (a + 8) 8) :
    table m b read = table m a read := by
  have size : count m b = count m a := congrArg BitVec.toNat len
  apply Subtype.ext
  apply List.ext_getElem
  · rw [table_length, table_length, size]
  intro j _ _
  rw [table_get, table_get, entry, entry, ptr]

/-- The copy decodes to the same transaction. -/
theorem SameHeader.body (same : SameHeader m base copy) : body m copy = body m base := by
  obtain ⟨⟨ip, ic⟩, op, oc⟩ := slices same
  have version : readLE m copy 8 = readLE m base 8 := by simpa using same 0
  have lock : readLE m (copy + 56) 8 = readLE m (base + 56) 8 := same 7
  rw [TxRead.body, TxRead.body, table_moved ip ic, table_moved op oc, version, lock]

/-- The copy names the same tables, records and scripts. -/
theorem SameHeader.spans (same : SameHeader m base copy) (span : Spans P m base)
    (header : Span P copy 64) : Spans P m copy := by
  obtain ⟨⟨ip, ic⟩, op, oc⟩ := slices same
  refine ⟨header, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [count, entry, ip, ic, op, oc]
  exacts [span.ins, span.outs, span.input, span.output, span.unlock, span.lock]

/-- The copy is aligned if its header is. -/
theorem SameHeader.aligned (same : SameHeader m base copy) (lined : Aligned m base)
    (header : copy.toNat % 8 = 0) : Aligned m copy := by
  obtain ⟨⟨ip, ic⟩, op, oc⟩ := slices same
  refine ⟨header, ?_, ?_, ?_, ?_⟩ <;> simp only [count, entry, ip, ic, op, oc]
  exacts [lined.ins, lined.outs, lined.input, lined.output]

/-- The copy has the same sizes. -/
theorem SameHeader.sized (same : SameHeader m base copy) (sized : Sized m base) :
    Sized m copy := by
  obtain ⟨⟨ip, ic⟩, op, oc⟩ := slices same
  refine ⟨⟨?_, ?_⟩, by rw [same.body]; exact sized.short⟩ <;>
    simp only [count, entry, ip, ic, op, oc]
  exacts [sized.full.unlock, sized.full.lock]

end BtcLean.Impl.ISA.Spend.TxRead
