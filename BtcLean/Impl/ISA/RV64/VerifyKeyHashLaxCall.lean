import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxScan
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictMarker

/-!
  # Empty scalar copies in the RV64 lax reader

  Checked claims:
  * The linked copy receives length zero when a scan exhausts its scalar.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent compactField)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args)
variable {old : Nat → Word} {upper : Bool} {ptr stop : Word}

/-- The lower overflow path sets a marker. The upper overflow path
enters the clearing sequence immediately. Both bypass the copy. -/
def wideSite (upper : Bool) : Word := coreRV64ParseDerLaxBase + if upper then 350 else 514

/-- Each fitting significant suffix reaches a checked copy call,
including a count of zero. A wide suffix takes the other branch. -/
def Decision (upper : Bool) (r old : Nat → Word) (m : Memory) (ptr : Word) (n : Nat)
    (s : State) : Prop :=
  PairHeld r s.regs ∧ s.mem = m ∧
    if n ≤ 32 then s.pc = coreRV64MemcpyPLTBase ∧ Args upper ptr n s.regs ∧ Other upper old s.regs
    else s.pc = wideSite upper ∧ (upper = false → Other upper old s.regs)

/-- A zero count already at a scalar copy site needs no byte load.
The pointer argument is the actual one-past address. -/
theorem emptyCall (image : Linked m) (atByte : Cursor upper r old q ptr 0) :
    CheckedArrives permissions ⟨scalarSite upper 0, q, m⟩ (Decision upper r old m ptr 0) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨held, src, len, kept⟩ := atByte
  cases upper
  · rw [show scalarSite false 0 = coreRV64ParseDerLaxBase + 294 by rfl]
    change q 9 + q 15 = ptr at src
    change q 12 = _ at len
    rv_window mapped ex
    rw [src, len, ite_eq_right (by decide)]
    rv_window mapped ex
    rw [held.2.2.2.2, len]
    refine ⟨_, .refl, held, rfl, ?_⟩
    rw [ite_eq_left (by decide)]
    exact ⟨rfl, ⟨rfl, held.1.1, rfl, rfl, len⟩, kept⟩
  rw [show scalarSite true 0 = coreRV64ParseDerLaxBase + 528 by rfl]
  change q 9 + q 22 = ptr at src
  change q 23 = _ at len
  rv_window mapped ex
  rw [held.2.2.2.2, len, src]
  refine ⟨_, .refl, held, rfl, ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨rfl, ⟨rfl, held.1.1, rfl, rfl, rfl⟩, kept⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
