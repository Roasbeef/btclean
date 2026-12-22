import BtcLean.Impl.ISA.X86.EngineWitnessInstalledHash
import BtcLean.Impl.ISA.X86.EngineWitnessEqual
import BtcLean.Impl.ISA.Spend.InitialPushSequence

/-!
  # The x86-64 transaction fields and four live P2PKH operands

  Checked claims:
  * Both original script slices remain readable after an initial OP_0.
  * The two renewed Step calls and the commitment push retain
    the transaction and both scripts through EQUALVERIFY readiness.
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

/-- A data push or a renewed Step preserves all immutable constructor
fields and the reset code separator. -/
theorem FromConstructor.push (held : FromConstructor m i sig h left)
    (frame : PushFrame (child old) (window 0) (window 2) left heap) :
    FromConstructor m i sig h heap := by
  apply held.after
  intro a n read
  obtain ⟨slot, _, main, index, tok, depth, _⟩ := read.dup
  exact frame a n slot main index tok depth

/-- Both script slices are present in the measured memory,
including a script whose first push is OP_0. -/
theorem installedInputsInitial
    (unlock : InitialPushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig ∧
      ParseInput permissions live m old 0x6000 0x9000 (word 25)
        (Script.payToPubKeyHashScript h) := by
  have first := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn ok) unlock.parses (unlock.pairLength.trans (by decide))
  have second := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.lockingIn ok) (keyHashParses size) ((keyHashLength size).le.trans (by decide))
  rw [keyHashLength size] at second
  exact ⟨first, second⟩

/-- Both input slices used by the interpreter come from the same installed memory. -/
theorem installedInputs
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig ∧
      ParseInput permissions live m old 0x6000 0x9000 (word 25)
        (Script.payToPubKeyHashScript h) := by
  exact installedInputsInitial (.inl unlock) size ok

/-- The handler returns through the dispatcher and the direct push
leaves all four inputs at the next Step. Neither repeat call nor
the push overwrites the original transaction header. -/
theorem installedReady
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    EqualReadyIn m i sig h signature key fun _ z => FromConstructor m i sig h z.mem := by
  obtain ⟨src, ctx⟩ := installedInputs unlock size ok
  have env := DigestLayout.setupIn ok
  have code := DigestLayout.executeCodeIn ok
  have parser := DigestLayout.parserIn ok
  have dispatch := DigestLayout.dispatchCodeIn ok
  apply HashThroughIn.continueWith (installedHash valid fit unlock size ok)
  rintro ret post placed stack ⟨origin, held⟩
  obtain ⟨t, back, kept⟩ :=
    placed.leave stack (DigestLayout.codeIn ok 31 rfl (by decide +kernel)) dispatch
  have fields := origin.restore stack.kept env code parser ctx
  rw [← back.memory] at fields held
  obtain ⟨v, trace, ready, items, first⟩ := back.againFramed kept fields src code size
  obtain ⟨out, pushed⟩ := origin.push ready items env code parser src ctx dispatch size
  obtain ⟨z, via, again, operands, second⟩ :=
    origin.equalReadyFramed ready pushed env code parser src ctx size
  exact ⟨origin, t, v, out, z, back, kept, trace, ready, items, pushed, via,
    again, operands, (equalCodeIn ok).after again.kept, (held.push first).push second⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
