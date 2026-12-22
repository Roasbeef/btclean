import BtcLean.Impl.ISA.Spend.ConstructorView

/-!
  # A represented transaction at the constructor and during Execute

  A loader supplies the stripped body and the two original scripts.
  The constructor and the signature code must use the same installed
  bytes. The other caller bytes are unrestricted.

  Checked claims:
  * The transaction layout and linked images are jointly realizable.
  * Keeping the transaction regions and the fixed fields recovers the
    whole stripped body at the engine's transaction address.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Memory)
open RV64.EngineWitness (Segment window)

variable {m heap : Memory} {body : TxBody} {i : Nat} {input : TxIn}
  {sig pk : List UInt8} {segments : List Segment} {flags : Script.Flags}

/-- The represented caller has the selected input and script, all
other transaction records, the locking script and all linked images. -/
structure ConstructorCaller (m : Memory) (body : TxBody) (i : Nat) (input : TxIn)
    (sig pk : List UInt8) (segments : List Segment) : Prop where
  /-- The transaction fields and nested scripts represent the supplied body. -/
  loader : TxFixture.Loader m body i input sig pk segments
  /-- Both scripts and the entire linked image are installed together. -/
  installed : Segment.Installed m (SplitFixture.parts i body.inputs.val.length sig pk segments)

/-- Installing the linked images on the transaction fixture represents
every bounded body and pair of bounded scripts with the given input. -/
theorem ConstructorCaller.place (bounds : TxLimits body)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000)
    (fits : Segment.ordered 0xf000 (segments ++ [.field 0x1000000 0x4000]) = true) :
    ConstructorCaller (TxFixture.memory body i input sig pk segments)
      body i input sig pk segments := by
  have loader : TxFixture.Loader (TxFixture.memory body i input sig pk segments)
      body i input sig pk segments :=
    ⟨bounds, selected, script, sigSmall, pkSmall, fits, .refl _⟩
  exact ⟨loader, .overlay loader.front⟩

/-- The engine's copy of the transaction addresses all the original
inputs and outputs after any path retaining the transaction regions. -/
theorem ConstructorCaller.embedded (caller : ConstructorCaller m body i input sig pk segments)
    (seen : ConstructorView m heap flags i) (kept : TxFixture.Kept m heap) :
    TxFixture.BodyAt heap (window 0 + 8) i body := by
  have updated : TxFixture.Loader heap body i input sig pk segments :=
    { caller.loader with kept := fun x h => (kept x h).trans (caller.loader.kept x h) }
  exact seen.bodyAt updated.complete kept

end BtcLean.Impl.ISA.Spend
