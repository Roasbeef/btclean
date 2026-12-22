import BtcLean.Impl.ISA.X86.EngineWitnessInstalledReady
import BtcLean.Impl.ISA.Spend.KeyHashPushes

/-!
  # The selected scripts remain in the engine on x86-64

  Checked claims:
  * Both script slices are present in the measured memory, including a script whose first
    push is empty.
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

/-- Both script slices are present in the measured memory,
including a script whose first push is empty. -/
theorem installedInputsForPushes
    (unlock : KeyHashPushes sig [signature, key]) (size : h.length = 20)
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

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
