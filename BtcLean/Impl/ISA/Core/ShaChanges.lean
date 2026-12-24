import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.Core.ShaAbsorb

/-!
  # A hash receiver across calls and unrelated writes

  A signing routine keeps a message in a receiver while it calls other
  functions and writes its locals.

  Checked claims:
  * A message in the receiver survives changes elsewhere.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV (Word Memory)

variable {m heap : Memory} {ctx : Word} {bytes : List UInt8} {qs : List (Word × Nat)}

/-- The receiver takes in exactly these bytes, whatever it held before. -/
def Absorbed (m heap : Memory) (ctx : Word) (input : List UInt8) : Prop :=
  ∀ bytes, Buffered m ctx bytes → bytes.length + input.length < 2 ^ 64 →
    Buffered heap ctx (bytes ++ input)

/-- A message in the receiver survives changes elsewhere. -/
theorem Buffered.changes (h : Buffered m ctx bytes) (keep : Changes qs m heap)
    (gap : Clear qs ctx 104) : Buffered heap ctx bytes := by
  refine ⟨?_, (keep.read (gap.field 96 8 (by decide))).trans h.count, h.fits, ?_⟩
  · rw [← h.state]
    unfold chaining
    congr 1
    funext i
    rw [keep.read (gap.field (4 * i.val) 4 (by omega))]
  intro i hi
  have fit : 32 + (pending bytes).length ≤ 104 := by
    rw [pending_length]
    omega
  exact (keep.byte (gap.field 32 _ fit) hi).trans (h.buffer i hi)

end BtcLean.Impl.ISA.Core.Sha
