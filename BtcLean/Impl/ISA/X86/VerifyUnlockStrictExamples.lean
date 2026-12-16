import BtcLean.Impl.ISA.X86.VerifyUnlockStrictAllWitness
import BtcLean.Impl.ISA.Spend.LegacyHashBadVerdict

/-!
  # Zero and oversized strict x86-64 signatures on one message

  The zero example needs no reset. The padded group order fits its
  slot but fails the first scalar request. The 33-byte cases clear
  the pair before a scalar request. All four use the same signing
  message, selected third input and parsed public key.

  Checked claims:
  * For each example and every writer scratch family, a checked
    public return restores the caller and reports false and status two.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

open Spend.LegacyHashExample

/-- The significant bytes determine the measured trial and reset.
Every scratch family permits a trace through that parser path to
the same public error as the independent Script test. -/
def BadScalarReturn (f : Fixture) (a b : List UInt8) (x z : Nat)
    (trial reset : Bool) : Prop :=
  StrictFields f.signature.data.dropLast a b x z ∧
  strictTrial a b = trial ∧ strictReset a b = reset ∧
  Script.scriptCheck .none allCoins 2 f.tx = false ∧
  PublicFieldsAll pointBytes pairBytes f.tx 2 f.input f.coin f.hash f.signature f.key a b false ∧
  ∀ choices, ∃ out,
    AllFieldsResult pointBytes pairBytes f.tx 2 f.input f.coin f.hash f.signature.data
      f.key.data a b choices false out ∧
    out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs ∧
    out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2

/-- The concrete key and scalar representations suffice for every
checked reply and a joint public rejection on each scratch family. -/
theorem BadScalarFields.publicX86 {f : Fixture} {a b : List UInt8} {x z : Nat}
    {trial reset : Bool} (fields : BadScalarFields f)
    (verdict : Script.scriptCheck .none allCoins 2 f.tx = false)
    (pair : StrictFields f.signature.data.dropLast a b x z)
    (attempt : strictTrial a b = trial) (cleared : strictReset a b = reset) :
    BadScalarReturn f a b x z trial reset := by
  obtain ⟨⟨_, weight, member⟩, order, coin, parsed, _, last, _⟩ := fields
  have run := reachFieldsAll_of_weight faithful_example weight member order f.selected coin
    f.seq f.pk f.size f.same f.good parsed last pair
  rw [verdict] at run
  refine ⟨pair, attempt, cleared, verdict, run, ?_⟩
  intro choices
  obtain ⟨out, checked, pc, value, status⟩ := run.witness choices
  exact ⟨out, checked, pc, checked.restored.1, checked.restored.2, value, status⟩

/-- Both zero INTEGERs use a successful compact call. ECDSA rejects
the zero scalar pair and the public checker returns status two. -/
theorem zeroAll_badX86 : BadScalarReturn zeroAll [] [] 1 1 false false :=
  BadScalarFields.publicX86 zeroAll_fields zeroAll_rejects zeroAll_shape.2
    (by decide) (by decide)

/-- The group order fits the first slot but fails the actual compact
request. A second request resets both values before rejection. -/
theorem orderAll_badX86 :
    BadScalarReturn orderAll (Secp256k1.Der.minimalBytesOfNat groupOrder) [1] 1 0 true true :=
  BadScalarFields.publicX86 orderAll_fields orderAll_rejects orderAll_shape.2.2.2
    (by decide +kernel) (by decide +kernel)

/-- A wide first INTEGER bypasses the trial call and takes the
reset path before the public rejection. -/
theorem wideFirstAll_badX86 :
    BadScalarReturn wideFirstAll (1 :: List.replicate 32 0) [1] 0 0 false true :=
  BadScalarFields.publicX86 wideFirstAll_fields wideFirstAll_rejects wideAll_shapes.2.2.2.2.1
    (by decide +kernel) (by decide +kernel)

/-- A wide second INTEGER takes the direct reset path and returns
the same public rejection. -/
theorem wideSecondAll_badX86 :
    BadScalarReturn wideSecondAll [1] (1 :: List.replicate 32 0) 0 0 false true :=
  BadScalarFields.publicX86 wideSecondAll_fields wideSecondAll_rejects wideAll_shapes.2.2.2.2.2
    (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
