import BtcLean.Impl.ISA.RV64.VerifySplitReady

/-!
  # RV64 growth and copy inputs at the locking call

  The second push can use a library call even when the first push
  copied a single byte inline.

  Checked claims:
  * The full-array overflow check still uses the linked reciprocal.
  * A multibyte locking payload sees the original memmove target.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {s t u : State}
  {bias base move sp low guard canary fn data stop fresh ptr buf array addr : Word}
  {live remaining : Word → Prop} {response : State → Option State} {n : Nat}
  {op : UInt8} {token : Script.Token} {tail bytes : List UInt8}

/-- The protected overflow constant still supplies the growth check. -/
theorem PairTables.protectedReads
    (h : PairTables p live m bias sp (r 15))
    (gap : DisjointRead low 144 (bias + coreRV64VectorOverflowBase) coreRV64VectorOverflow.size)
    (keep : ∀ x k, Protected live sp low (r 15) x k → readLE heap x k = readLE m x k) :
    PairTables p live heap bias sp (r 15) := by
  obtain ⟨code, read, outside⟩ := h
  exact ⟨⟨code.span, code.apart, Protected.mapped ⟨code.span, gap, outside⟩ keep code.mapped⟩,
    read, outside⟩

/-- A protected jump slot and stub still resolve to the same library. -/
theorem PairLibrary.protectedReads
    (h : PairLibrary p live bias move sp (r 15) m n)
    (write : Span p.writable low 144)
    (gap : DisjointRead low 144 (bias + coreRV64MemmoveSlot) 8)
    (keep : ∀ x k, Protected live sp low (r 15) x k → readLE heap x k = readLE m x k) :
    PairLibrary p live bias move sp (r 15) heap n := by
  intro many
  obtain ⟨⟨image, ex, read, value, align⟩, code, safe, slot, outside, clear⟩ := h many
  have text := Protected.ofText write ex code safe
  exact ⟨⟨text.mapped keep image, ex, read, (keep _ _ ⟨slot, gap, outside⟩).trans value, align⟩,
    code, safe, slot, outside, clear⟩

end BtcLean.Impl.ISA.RV64.Verify
