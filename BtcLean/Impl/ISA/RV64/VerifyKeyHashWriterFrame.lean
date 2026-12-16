import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterArgument

/-!
  # Register spills across RV64 signing writes

  Write may change the entire private stack below its caller and
  the live receiver. The signature hash mode, header fields and
  saved registers occupy the gap between or the area above them.

  Checked claims:
  * All signing writes preserve the live mode slots and caller saves.
  * The original checker data above the frame remains available.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {before chunk : List UInt8} {ret : Word}

/-- The callee stack and receiver bound the effects of a Write
and of its nested calls below the signature hash frame. -/
def Changes (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead 0x7000 (hashFrame.toNat - 0x7000) a n →
    DisjointRead context 104 a n → readLE heap a n = readLE m a n

/-- A SHA-256 reply uses at most the scratch below the signing
frame, including when invoked from the count writer. -/
theorem Request.changes (h : Request before chunk ret s) (ok : Reply s t)
    (top : (s.regs 2).toNat ≤ hashFrame.toNat) : Changes s.mem t.mem := by
  intro a n low high
  apply h.keeps ok _ high
  intro j hj
  exact Nat.le_trans (Nat.sub_le_sub_right top _) (low j hj)

/-- Two updates to the same scratch and receiver leave the same
set of disjoint reads unchanged. -/
theorem Changes.trans {out : Memory} (h : Changes m heap) (k : Changes heap out) :
    Changes m out :=
  fun a n low high => (k a n low high).trans (h a n low high)

/-- The signature checker and every caller above it survive a write. -/
theorem Changes.writes (h : Changes m heap) : PubWrites m heap := by
  intro a n gap
  exact h _ _ (gap.storeField 0 (hashFrame.toNat - 0x7000) (by decide))
    (gap.storeField 944 104 (by decide))

/-- The caller saves, hash destination, original mode and guard
remain in their slots through the update. -/
theorem Changes.saved (h : Changes m heap) (old : HashSaved r m) : HashSaved r heap := by
  unfold Changes at h
  simpa (disch := exact away (by decide)) only [HashSaved, h] using old

/-- Both live branch masks remain in place after Write returns. -/
theorem Changes.modes {method : UInt8} (h : Changes m heap)
    (old : readLE m (hashFrame + 8) 8 = word method.toNat &&& 31 ∧
      readLE m (hashFrame + 16) 8 = mask method) :
    readLE heap (hashFrame + 8) 8 = word method.toNat &&& 31 ∧
    readLE heap (hashFrame + 16) 8 = mask method := by
  unfold Changes at h
  simpa (disch := exact away (by decide)) only [h] using old

/-- Two computations confined to the area below the checker compose. -/
theorem below_trans {out : Memory} (h : PubWrites m heap) (k : PubWrites heap out) :
    PubWrites m out :=
  fun a n gap => (k a n gap).trans (h a n gap)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
