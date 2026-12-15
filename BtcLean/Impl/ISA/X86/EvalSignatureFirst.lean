import BtcLean.Impl.ISA.X86.EvalSignatureSmall

/-!
  # The first relocated header byte

  The helper always transfers byte zero. It then tests bit one
  of the old size. Both PUSHDATA headers take the same remaining
  two-byte path.

  Checked claims:
  * The first store uses the actual first byte of the direct object.
  * Length one reaches publication and lengths two and three reach
    the final word load.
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

/-- The one-byte transfer copies the first direct byte to the allocation. -/
def firstAt (m : Memory) (script data : Word) : Memory :=
  storeLE 1 m data (readLE m script 1)

/-- The checked first-byte store leaves all registers except RDX
intact and the bit test selects the remaining transfer by length. -/
theorem resizeFirst
    (code : Mapped base coreAMD64PrevectorChange m)
    (ex : UserSpan p.executable base coreAMD64PrevectorChange.size)
    (dst : r 0 = data) (obj : r 3 = script) (old : r 12 = word h)
    (read : UserSpan p.readable script 1) (write : UserSpan p.writable data 1)
    (pos : 0 < h) (small : h ≤ 3) :
    CheckedArrives p ⟨base + 158, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if h = 1 then 173 else 308) ∧ t.fsBase = fs ∧
      t.mem = firstAt m script data ∧ ∀ j, j ≠ 2 → t.regs j = r j) := by
  x86_block code
  simp only [dst, obj, zeroAdd, addZero]
  refine ⟨read, write, ?_⟩
  have written := code.afterStore 1 (readLE m script 1) (Payload.textAway write ex)
  x86_block written
  rw [old]
  by_cases one : h = 1
  · rw [one, ite_eq_right (by decide)]
    refine ⟨(ex.2 173 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ?_⟩
    intro j hj
    simp only [put_apply, ite_eq_right hj]
  have few : h = 2 ∨ h = 3 := by omega
  rw [ite_eq_left (by rcases few with rfl | rfl <;> decide)]
  refine ⟨(ex.2 308 (by decide +kernel)).1, _, .refl, by rw [ite_eq_right one]; rfl,
    rfl, rfl, ?_⟩
  intro j hj
  simp only [put_apply, ite_eq_right hj]

end BtcLean.Impl.ISA.X86.Eval.Signature
