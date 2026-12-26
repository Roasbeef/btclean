import BtcLean.Impl.ISA.GoSink

/-!
  # The addresses of a slice

  A caller of a serializer routine knows that a slice is readable and in use.
  The routine wants the slice among its inputs. The predicate `InSlice` adds
  exactly these addresses to the inputs.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The addresses of `n` bytes at `b`. -/
def InSlice (b : Word) (n : Nat) (x : Word) : Prop := ∃ i < n, x = b + word i

variable {P : Word → Prop} {b o x : Word} {k n : Nat}

/-- The addresses are a span. -/
theorem InSlice.span (span : Span P b n) : Span (InSlice b n) b n :=
  ⟨span.1, fun i hi => ⟨i, hi, rfl⟩⟩

/-- What holds on the span holds at each address. -/
theorem InSlice.all (span : Span P b n) (mem : InSlice b n x) : P x := by
  obtain ⟨i, hi, rfl⟩ := mem
  exact span.2 i hi

/-- An object apart from the slice contains none of its addresses. -/
theorem InSlice.clear (clear : Clear [(o, k)] b n) (mem : InSlice b n x) : k ≤ (x - o).toNat := by
  obtain ⟨i, hi, rfl⟩ := mem
  exact clear _ (.head _) i hi

end BtcLean.Impl.ISA
