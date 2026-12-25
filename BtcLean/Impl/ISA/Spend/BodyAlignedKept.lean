import BtcLean.Impl.ISA.Spend.BodyAligned

/-!
  # The alignment of a Go transaction in a later memory

  Checked claims:
  * The alignment of the tables and records depends only on the bytes of the
    transaction.
-/

namespace BtcLean.Impl.ISA.Spend.TxRead

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {P : Word → Prop} {m heap : Memory} {base : Word}

/-- The transaction stays aligned through every step that keeps its bytes. -/
theorem Aligned.kept (h : Aligned m base) (same : ∀ x, P x → heap x = m x)
    (span : Spans P m base) : Aligned heap base := by
  have field (off : Nat) (fits : off + 8 ≤ 64) := Spans.keep same (span.header.field off 8 fits)
  have size (off : Nat) (fits : off + 16 ≤ 64) :
      count heap (base + word off) = count m (base + word off) := by
    rw [count, count, BitVec.add_assoc]
    refine congrArg BitVec.toNat ?_
    have := field (off + 8) (by omega)
    rwa [show BitVec.ofNat 64 (off + 8) = word off + 8 from BitVec.ofNat_add off 8] at this
  have row {off j : Nat} (fits : off + 16 ≤ 64)
      (table : Span P (readLE m (base + word off) 8) (8 * count m (base + word off)))
      (lt : j < count m (base + word off)) :
      entry heap (base + word off) j = entry m (base + word off) j := by
    rw [entry, entry, show readLE heap (base + word off) 8 = _ from field off (by omega)]
    exact Spans.keep same (table.field (8 * j) 8 (by omega))
  refine ⟨h.header, ?_, ?_, fun j lt => ?_, fun j lt => ?_⟩
  · rw [show readLE heap (base + 8) 8 = _ from field 8 (by decide)]
    exact h.ins
  · rw [show readLE heap (base + 32) 8 = _ from field 32 (by decide)]
    exact h.outs
  · rw [show count heap (base + 8) = _ from size 8 (by decide)] at lt
    rw [show entry heap (base + 8) j = _ from row (off := 8) (by decide) span.ins lt]
    exact h.input j lt
  rw [show count heap (base + 32) = _ from size 32 (by decide)] at lt
  rw [show entry heap (base + 32) j = _ from row (off := 32) (by decide) span.outs lt]
  exact h.output j lt

end BtcLean.Impl.ISA.Spend.TxRead
