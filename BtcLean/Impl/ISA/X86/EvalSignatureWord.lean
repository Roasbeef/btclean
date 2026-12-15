import BtcLean.Impl.ISA.X86.EvalSignatureFirst

/-!
  # Moving the last two bytes of a prefixed length

  The final two-byte move reads offsets zero and one for PUSHDATA1.
  It overlaps the first transfer at byte zero in that case. For
  PUSHDATA2 it reads offsets one and two.

  Checked claims:
  * The exact two-byte load and store finish at publication.
  * Both operands start at the old size minus two.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The last two bytes of an inline header are transferred as one word. -/
def lastAt (m : Memory) (script data : Word) (h : Nat) : Memory :=
  storeLE 2 m (data + word (h - 2)) (readLE m (script + word (h - 2)) 2)

/-- A two-byte or three-byte header reaches publication after copying
its final word, leaving all registers except RCX and RDX intact. -/
theorem resizeWord
    (code : Mapped base coreAMD64PrevectorChange m)
    (ex : UserSpan p.executable base coreAMD64PrevectorChange.size)
    (dst : r 0 = data) (obj : r 3 = script) (old : r 12 = word h)
    (read : UserSpan p.readable script h) (write : UserSpan p.writable data h)
    (second : 2 ≤ h) (small : h ≤ 3) :
    CheckedArrives p ⟨base + 308, r, f, m, fs⟩ (fun t =>
      t.pc = base + 173 ∧ t.fsBase = fs ∧ t.mem = lastAt m script data h ∧
      ∀ j, j ≠ 1 → j ≠ 2 → t.regs j = r j) := by
  have endAt : h - 2 + 2 ≤ h := by omega
  have zx := (Spend.signatureWord (Nat.le_trans small (by decide))).1
  have diff : word h + -2 = word (h - 2) := by
    have few : h = 2 ∨ h = 3 := by omega
    rcases few with rfl | rfl <;> decide
  x86_block code
  simp only [dst, obj, old, zx, zeroAdd, diff]
  refine ⟨read.field (h - 2) 2 endAt, write.field (h - 2) 2 endAt, ?_⟩
  have safe := (Payload.textAway write ex).storeField (h - 2) 2 endAt
  have written := code.afterStore 2 (readLE m (script + word (h - 2)) 2) safe
  x86_block written
  refine ⟨(ex.2 173 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ?_⟩
  intro j a b
  simp only [put_apply, ite_eq_right a, ite_eq_right b]

end BtcLean.Impl.ISA.X86.Eval.Signature
