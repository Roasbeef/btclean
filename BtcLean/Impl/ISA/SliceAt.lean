import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.HashSlice
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.SliceArg

/-!
  # A Go slice header in memory

  A record that holds a byte slice has three words for it: the address, the
  length and the capacity. The bytes themselves lie elsewhere. A routine that
  only reads them treats the header and the bytes as inputs.

  Checked claims:
  * The slice depends only on its header and on its bytes.
  * A routine can pass such a slice to a callee in three registers.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The slice header at `a` describes these bytes, which satisfy `P`. -/
structure SliceAt (P : Word → Prop) (m : Memory) (a : Word) (bytes : List UInt8) : Prop where
  /-- The length. -/
  size : readLE m (a + 8) 8 = word bytes.length
  /-- The slice fits its capacity, which is a positive machine integer. -/
  room : bytes.length ≤ (readLE m (a + 16) 8).toNat ∧ (readLE m (a + 16) 8).toNat < 2 ^ 63
  /-- The bytes lie in permitted memory. -/
  span : Span P (readLE m a 8) bytes.length
  /-- The bytes. -/
  bytes : ShaReply.argument m (readLE m a 8) (word bytes.length) = bytes

/-- The slice as an argument of a callee. -/
theorem SliceAt.arg {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop}
    {start m : Memory} {g c cap : Word} {bytes : List UInt8} {d top : Nat}
    (h : SliceAt (fun x => p.readable x ∧ I x) start c bytes) (f : GoFrame p H a g I start m)
    (deep : d ≤ a.depth) (fits : top ≤ a.top) (at_ : cap = readLE start (c + 16) 8) :
    SliceArg p H ⟨a.sp, d, top⟩ m (readLE start c 8) (word bytes.length) cap bytes := by
  subst at_
  have small : (word bytes.length).toNat = bytes.length :=
    Nat.mod_eq_of_lt (by have := h.room; have := (readLE start (c + 16) 8).isLt; omega)
  exact ⟨rfl, h.room, (Source.input f (h.span.mono fun _ h => h.1)
    (h.span.mono fun _ h => h.2)).enter f deep fits, (f.argument (by
      rw [small]; exact h.span.mono fun _ h => h.2)).trans h.bytes⟩

/-- The slice stays valid if its header and its bytes do. -/
theorem SliceAt.kept {P : Word → Prop} {m heap : Memory} {a : Word} {bytes : List UInt8}
    (h : SliceAt P m a bytes) (same : ∀ x, P x → heap x = m x) (header : Span P a 24) :
    SliceAt P heap a bytes := by
  have ptr : readLE heap a 8 = readLE m a 8 :=
    Taproot.read_kept same (by simpa using header.field 0 8 (by decide))
  have cap := Taproot.read_kept same (header.field 16 8 (by decide))
  have small : (word bytes.length).toNat = bytes.length :=
    Nat.mod_eq_of_lt (by have := h.room; have := (readLE m (a + 16) 8).isLt; omega)
  refine ⟨(Taproot.read_kept same (header.field 8 8 (by decide))).trans h.size,
    by rw [show readLE heap (a + 16) 8 = _ from cap]; exact h.room,
    by rw [ptr]; exact h.span, ?_⟩
  rw [ptr]
  refine Eq.trans ?_ h.bytes
  unfold ShaReply.argument
  congr 1
  funext j
  exact congrArg UInt8.ofBitVec (same _ (h.span.2 j (j.isLt.trans_eq small)))

end BtcLean.Impl.ISA
