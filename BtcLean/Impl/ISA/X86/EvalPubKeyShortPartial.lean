import BtcLean.Impl.ISA.X86.EvalPubKeyShortLane

/-!
  # Partially populated compact integer slots on x86-64

  The first and last stores need not be adjacent. Keeping the prefix
  known to be complete lets the aligned loop account for intervening
  stores, including any bytes repeated by the final iteration.

  Checked claims:
  * Each measured store preserves the slot padding and grows the
    known prefix. A full prefix gives the checked compact field.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {m heap : Memory} {src dst : Word} {a : List UInt8} {k n off width j : Nat}

/-- One compact slot contains zero padding and the first k bytes of
the significant part. Reads disjoint from the slot are preserved. -/
structure PartialField (m heap : Memory) (dst : Word) (a : List UInt8) (k : Nat) : Prop where
  /-- The significant bytes fit the slot. -/
  fits : a.length ≤ 32
  /-- Writes stay inside the 32-byte slot. -/
  frame : Framed m heap dst 32
  /-- The initializer supplies all required leading zeros. -/
  padding : ∀ j, j < 32 - a.length → heap (dst + word j) = 0
  /-- The checked prefix contains the corresponding source bytes. -/
  bytes : ∀ j, ∀ hj : j < a.length, j < k →
    heap (dst + word (32 - a.length + j)) = a[j].toBitVec

/-- The cleared slot contains the required padding before its first write. -/
theorem PartialField.initial (zero : FieldAt m dst (List.replicate 32 0))
    (fits : a.length ≤ 32) : PartialField m m dst a 0 := by
  refine ⟨fits, fun _ _ _ => rfl, ?_, by simp⟩
  intro j hj
  rw [zero j (by rw [List.length_replicate]; omega), List.getElem_replicate]
  rfl

/-- Every store uses the same original significant bytes and extends
the covered prefix by all the new positions it supplies. -/
theorem PartialField.store (h : PartialField m heap dst a k)
    (source : FieldAt m src a) (gap : DisjointRead dst 32 src a.length)
    (kind : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (fits : off + width ≤ a.length)
    (next : ∀ j, j < n → j < k ∨ off ≤ j ∧ j < off + width) :
    PartialField m
      (storeLE width heap (dst + word (32 - a.length + off))
        (readLE heap (src + word off) width)) dst a n := by
  have le := h.fits
  have small : 32 - a.length + off + width ≤ 32 := by omega
  refine ⟨le, h.frame.write (by simp [word]; omega), ?_, ?_⟩
  · intro i hi
    rw [lane_miss _ _ _ small (by omega) (by omega)]
    exact h.padding _ hi
  intro i hi lt
  by_cases hit : off ≤ i ∧ i < off + width
  · rw [h.frame _ _ (gap.field off width fits)]
    exact lane_hit heap dst kind source fits hit
  rw [lane_miss _ _ _ small (by omega) (by omega)]
  exact h.bytes _ hi ((next i lt).resolve_right hit)

/-- After the full significant prefix has been copied, the slot reads
back as the independent compact field. -/
theorem PartialField.complete (h : PartialField m heap dst a a.length) :
    FieldAt heap dst (compactField a) := by
  apply FieldAt.append.mpr
  constructor
  · intro i hi
    rw [List.length_replicate] at hi
    simpa using h.padding i hi
  intro i hi
  rw [List.length_replicate, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  exact h.bytes i hi hi

end BtcLean.Impl.ISA.X86.Eval.PubKey
