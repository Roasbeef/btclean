import BtcLean.Impl.ISA.ObjectFields
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # A store to an object that a Go routine owns on x86-64

  Checked claims:
  * A store to the object is allowed, and it leaves the code of the routine
    alone.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {o w x : Word} {n : Nat}
  {I : Word → Prop} {first m heap : Memory} {l : Fields} {post : State → Prop}

/-- The routine stores a field of its object and continues with its code. -/
theorem fill {pc base fs : Word} {r : Nat → Word} {f : Flags} {code : Array (BitVec 8)}
    (user : Canonical p) (h : Filled o n first l m) (own : GoOwned p H a I o n heap)
    (span : Span I base code.size) (text : Mapped base code m) (off k : Nat)
    (avoid : Avoid l [(off, k)] n) (inner : off + k ≤ n)
    (value : ∀ q, readLE (storeLE k q (o + word off) w) (o + word off) k = x)
    (run : ∀ q, Filled o n first ((off, k, x) :: l) q → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (o + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (o + word off) w, fs⟩ post := by
  have next := h.store (w := w) own.write.1 off k avoid inner (value m)
  refine ⟨user.write (own.write.field off k inner), run _ next ?_⟩
  have step : Changes [(o, n)] m (storeLE k m (o + word off) w) :=
    .store (List.mem_singleton_self _) inner rfl _ _
  exact step.mapped (own.spare span) text

/-- The same rule for the first field. -/
theorem fillBase {pc base fs : Word} {r : Nat → Word} {f : Flags} {code : Array (BitVec 8)}
    (user : Canonical p) (h : Filled o n first l m) (own : GoOwned p H a I o n heap)
    (span : Span I base code.size) (text : Mapped base code m) (k : Nat)
    (avoid : Avoid l [(0, k)] n) (inner : 0 + k ≤ n)
    (value : ∀ q, readLE (storeLE k q o w) o k = x)
    (run : ∀ q, Filled o n first ((0, k, x) :: l) q → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable o k ∧ CheckedArrives p ⟨pc, r, f, storeLE k m o w, fs⟩ post := by
  have zero : o + word 0 = o := BitVec.add_zero _
  have done := fill (w := w) (x := x) (pc := pc) (r := r) (f := f) (fs := fs) user h own span
    text 0 k avoid inner (by rw [zero]; exact value) run
  rwa [zero] at done

end BtcLean.Impl.ISA.X86
