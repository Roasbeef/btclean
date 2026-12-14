import BtcLean.Impl.ISA.X86.EngineWitnessDigestCall

/-!
  # An installed x86-64 P2PKH caller with preserved transaction fields

  Checked claims:
  * The original segment loader supplies an installed image.
  * The checked call reaches the HASH160 allocation request over
    any such image. The engine at the handler entry still contains
    its constructor fields, including the transaction header.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- Loading the original segments keeps the same script bytes, machine
code and table entries required for the installed execution. -/
theorem stock (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    Segment.Installed (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)) :=
  .stock (DigestLayout.ordered valid fit (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)))

/-- On any memory carrying the selected fields and linked images,
the checked hash request and the preserved fields describe the
same engine. The extra storage may include the transaction body. -/
theorem installedRequest
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ v out, RequestAt m i sig h signature key v out ∧ FromConstructor m i sig h v.mem := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have env := DigestLayout.setupIn ok
  have image := DigestLayout.parserIn ok
  let e := SplitFixture.entryIn (permit := UserSpan permissions.readable)
    valid fit ok (fun _ _ hi => readable (hi.trans (by decide)))
  obtain ⟨v, run, handler, fields⟩ :=
    mappedOnIn ok unlock size e rfl rfl env (DigestLayout.stackSetupIn ok) image
      (DigestLayout.executeCodeIn ok) (DigestLayout.dispatchCodeIn ok)
      (DigestLayout.dropCodeIn ok)
      (DigestLayout.codeIn ok 41 rfl (by decide +kernel))
      (DigestLayout.codeIn ok 31 rfl (by decide +kernel))
  obtain ⟨out, req, head, link, before⟩ :=
    run.allocateOn (ok.readField (i := 6) rfl) image
      (DigestLayout.codeIn ok 39 rfl (by decide +kernel)) handler
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) unlock.parses small
  exact ⟨v, out, run.requestAt unlock src env req head link before, fields⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
