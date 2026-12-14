import BtcLean.Impl.ISA.X86.EngineWitnessInstalled
import BtcLean.Impl.ISA.X86.EngineWitnessHashKept

/-!
  # The x86-64 SHA-256 call over installed segments

  Checked claims:
  * The checked call on the real key and the preserved constructor
    fields use the same caller, allocator request and new object.
  * The SHA-256 response and the RIPEMD-160 setup preserve the
    handler fields outside the shared scratch area.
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

/-- The explicit newobject request, its checked continuation and the
next CALL supply the input bytes at the SHA-256 primitive entry. -/
theorem installedSha
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ v out t u, RequestAt m i sig h signature key v out ∧ FromConstructor m i sig h v.mem ∧
      DigestCall sig signature key out t ∧ ShaCall sig signature key t u ∧
      ShaAt m i sig h signature key u ∧ DigestKept out.mem u.mem := by
  obtain ⟨v, out, request, fields⟩ := installedRequest valid fit unlock size ok
  obtain ⟨t, call⟩ := request.invokeWith (DigestLayout.codeIn ok 31 rfl (by decide +kernel))
    (request.respondWith (DigestLayout.typesIn ok))
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) unlock.parses small
  have run := request.enteredHash call src small (DigestLayout.hashesIn ok)
  obtain ⟨u, sha⟩ := run.toSha (ok.readField (i := 6) rfl) (DigestLayout.parserIn ok)
  exact ⟨v, out, t, u, request, fields, call, sha, run.enteredSha sha src unlock,
    call.upper.trans sha.upper⟩

/-- The three RIPEMD-160 images are present in the same supplied memory. -/
theorem ripemdCodeIn {pk : List UInt8}
    (ok : Segment.Installed m (DigestLayout.parts i count sig pk)) : RipemdCode m :=
  ⟨DigestLayout.codeIn ok 19 rfl (by decide +kernel),
    DigestLayout.codeIn ok 17 rfl (by decide +kernel),
    DigestLayout.codeIn ok 18 rfl (by decide +kernel)⟩

/-- The SHA reply and the checked RIPEMD-160 preparation leave
all existing handler fields above their stack writes intact. -/
theorem WriteAt.preserve {back : State}
    (call : WriteAt m sig signature key u back t w) :
    DigestKept u.mem w.mem :=
  ((DigestKept.stack call.1.1.1.effect (by decide) (by decide)).trans call.1.2.1.upper).trans
    (.stack call.2.1.effect (by decide) (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
