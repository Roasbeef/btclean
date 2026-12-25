import BtcLean.Impl.ISA.SliceAt

/-!
  # The bytes of a Go slice in memory

  Checked claims:
  * Each byte of the slice is in memory at its place.
  * The slice stays valid if the three words of its header and its bytes keep
    their values.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {P Q : Word → Prop} {m heap : Memory} {a : Word} {bytes : List UInt8}

/-- The length fits in a word. -/
theorem SliceAt.small (h : SliceAt P m a bytes) : (word bytes.length).toNat = bytes.length :=
  Nat.mod_eq_of_lt (by have := h.room; have := (readLE m (a + 16) 8).isLt; omega)

/-- A byte of the slice. -/
theorem SliceAt.byte (h : SliceAt P m a bytes) (i : Nat) (hi : i < bytes.length) :
    m (readLE m a 8 + word i) = bytes[i].toBitVec := by
  have eq := congrArg (·[i]?) h.bytes
  simp only [ShaReply.argument, List.getElem?_ofFn, h.small, hi, dite_true,
    List.getElem?_eq_getElem hi, Option.some.injEq] at eq
  exact congrArg UInt8.toBitVec eq

/-- The slice in a memory with the same header and the same bytes. -/
theorem SliceAt.moved (h : SliceAt P m a bytes) (same : ∀ x, P x → heap x = m x)
    (sub : ∀ x, P x → Q x) (ptr : readLE heap a 8 = readLE m a 8)
    (len : readLE heap (a + 8) 8 = readLE m (a + 8) 8)
    (cap : readLE heap (a + 16) 8 = readLE m (a + 16) 8) : SliceAt Q heap a bytes := by
  refine ⟨len.trans h.size, h.room.trans_eq (congrArg BitVec.toNat cap).symm, by
    rw [ptr]; exact h.span.mono sub, ?_⟩
  rw [ptr]
  refine Eq.trans ?_ h.bytes
  unfold ShaReply.argument
  congr 1
  funext j
  exact congrArg UInt8.ofBitVec (same _ (h.span.2 j (j.isLt.trans_eq h.small)))

end BtcLean.Impl.ISA
