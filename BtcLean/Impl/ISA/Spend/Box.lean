import BtcLean.Impl.ISA.RuntimeData

/-!
  # Copying a Go error value

  The runtime converts a concrete 24-byte error to an interface by
  copying it into an allocation. The copy contract is independent of
  the code, the string header and the decision made by the caller.

  Checked claims:
  * Every three-word input has the same fields after boxing.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (Storage)
open BtcLean.Impl.ISA.RV64 (Span)

/-- The allocation has a nonzero aligned address, lies outside both the
constructor frame and the protected bytes, and contains the three words passed to convT. -/
def Copies (protect readable : Word → Prop) (m out : Memory) (sp src dst : Word) : Prop :=
  Storage protect readable dst 24 ∧ dst.toNat % 8 = 0 ∧
  DisjointRead sp 296 dst 24 ∧
  ∀ off : Word, off.toNat + 8 ≤ 24 → readLE out (dst + off) 8 = readLE m (src + off) 8

/-- The error number and the two words of the description string. -/
def ErrorAt (m : Memory) (addr code ptr len : Word) : Prop :=
  readLE m addr 8 = code ∧ readLE m (addr + 8) 8 = ptr ∧ readLE m (addr + 16) 8 = len

/-- Returning a copy preserves every field of the caller's error. -/
theorem Copies.fields {protect readable : Word → Prop} {m out : Memory}
    {sp src dst code ptr len : Word} (h : Copies protect readable m out sp src dst)
    (fields : ErrorAt m src code ptr len) : ErrorAt out dst code ptr len := by
  have first := h.2.2.2 0 (by decide)
  rw [show dst + 0 = dst from BitVec.add_zero _, show src + 0 = src from BitVec.add_zero _] at first
  exact ⟨first.trans fields.1, (h.2.2.2 8 (by decide)).trans fields.2.1,
    (h.2.2.2 16 (by decide)).trans fields.2.2⟩

/-- Outside its own frame, the constructor leaves protected reads
untouched if the runtime preserves their individual bytes. -/
theorem preserved {protect : Word → Prop} {m localHeap out : Memory} {sp : Word}
    (frame : Scan.Framed m localHeap sp 296)
    (kept : Tokenizer.Keeps protect localHeap out) :
    ∀ a n, Span protect a n → DisjointRead sp 296 a n → readLE out a n = readLE m a n :=
  fun a n safe apart => (kept.read safe).trans (frame a n apart)

end BtcLean.Impl.ISA.Spend
