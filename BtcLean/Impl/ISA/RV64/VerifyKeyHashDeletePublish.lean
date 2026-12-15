import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteTail

/-!
  # Publishing the shortened inline script in RV64 Core

  The linked assignment stores the 32-bit length and the full 28-byte
  inline storage. The final 24 bytes remain outside the returned script.

  Checked claims:
  * deletePublish reaches the common return with the real stores in order.
  * publishInline_frame bounds the writes by the 32-byte destination.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}


/-- The five interleaved loads and stores of the inline assignment.
All four source loads use the memory in effect at that point. -/
def publishInline (m : Memory) : Memory :=
  let a := readLE m (deleteFrame + 72) 8
  let b := BitVec.signExtend 64 ((readLE m (deleteFrame + 96) 4).truncate 32)
  let m := storeLE 4 m (checkFrame + 84) 4
  let m := store64 m (checkFrame + 56) a
  let c := readLE m (deleteFrame + 80) 8
  let m := storeLE 4 m (checkFrame + 80) b
  let m := store64 m (checkFrame + 64) c
  let d := readLE m (deleteFrame + 88) 8
  store64 m (checkFrame + 72) d

/-- The inline publication can write only inside the 32-byte locking
script object in the caller. -/
theorem publishInline_frame (m : Memory) :
    Framed m (publishInline m) (checkFrame + 56) 32 := by
  intro a k gap
  dsimp only [publishInline, store64]
  erw [(gap.storeField 16 8 (by decide)).read_store _ _,
    (gap.storeField 8 8 (by decide)).read_store _ _,
    (gap.storeField 24 4 (by decide)).read_store _ _,
    (gap.storeField 0 8 (by decide)).read_store _ _,
    (gap.storeField 28 4 (by decide)).read_store _ _]

/-- The original count selects inline assignment. Core stores four
and transfers the inline data before jumping to the common epilogue. -/
theorem deletePublish
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : CountRegs r q 1) (obj : q 24 = checkFrame + 56) (newLen : q 18 = 4)
    (oldLen : readLE m (checkFrame + 84) 4 = 25) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 624, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 772 ∧ CountRegs r t.regs 1 ∧
      t.mem = publishInline m) := by
  obtain ⟨top, gp, tp, found⟩ := regs
  rv_window mapped ex
  rw [obj]
  erw [oldLen]
  refine ⟨access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rv_stores mapped ex as first with [obj, newLen, top]
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rv_stores first ex as next with [obj, top]
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rv_stores next ex as final with [obj]
  exact ⟨_, .refl, rfl, ⟨top, gp, tp, found⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
