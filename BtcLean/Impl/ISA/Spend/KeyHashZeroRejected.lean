import BtcLean.Impl.ISA.Spend.KeyHashPushCheckSig
import BtcLean.Impl.ISA.Spend.KeyHashPushReject
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroTerminal
import BtcLean.Impl.ISA.X86.EngineWitnessZeroTerminal

/-!
  # Both public Execute returns after a zero-length signature and a key

  The digest comparison controls the next opcode. A mismatch exits
  at EQUALVERIFY. Equality reaches the actual CHECKSIG handlers and
  the two direct key checks before the terminal false conversion.

  Checked claims:
  * Both public returns retain their measured paths, PCs and verdicts.
  * All four independent comparison scratch images are quantified.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {op : UInt8} {key : Token} {rv r z : Btcd.RiscV.State} {x g w : X86.State}
  {r₁ r₂ r₃ x₁ x₂ x₃ : Memory}

/-- With a zero-length signature both measured engines reject. Equality
and inequality at EQUALVERIFY lead to different checked conclusions. -/
structure ZeroRejected (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (sig hash : List UInt8) (op : UInt8) (key : Token)
    (rv : Btcd.RiscV.State) (x : X86.State) (z : Btcd.RiscV.State) (w : X86.State)
    (rl rr xl xr : Memory) (out : Btcd.RiscV.State) (last : X86.State) (ok : Bool) : Prop where
  /-- The checked comparison selects the public return path. -/
  paths : if Hash160.hash160 key.data = hash then
    ∃ rf xf,
      CheckReached mr mx flags body i sig hash ⟨op, []⟩ key rv x z w rl rr xl xr rf xf ∧
      RV64.EngineWitness.WithWitness.ZeroExecute mr flags i sig hash op key rf out ok ∧
      X86.EngineWitness.WithWitness.ZeroExecute mx flags i sig hash op key xf last ok
    else Rejected mr mx flags body i sig hash ⟨op, []⟩ key rv x z w rl rr xl xr out last ok
  /-- Each Execute call returned through its actual link. -/
  pc : out.pc = 0x5000 ∧ last.pc = 0x5000
  /-- The same verdict is observable through both error interfaces. -/
  abi : (out.regs 10 == 0) = ok ∧ (last.regs 0 == 0) = ok

/-- Every comparison scratch choice reaches error 21 on a mismatch
and error 10 on a matching key. The signature is a zero-length push. -/
theorem DigestReached.zeroReject
    (calls : DigestReached mr mx flags body i sig hash ⟨op, []⟩ key rv x r g
      r₁ r₂ r₃ x₁ x₂ x₃ z w)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (push : ZeroSignaturePush sig op key) (size : hash.length = 20) :
    ∀ rl rr xl xr, ∃ out last,
      ZeroRejected mr mx flags body i sig hash op key rv x z w rl rr xl xr out last false := by
  have seq : KeyHashPushes sig [⟨op, []⟩, key] := .inr ⟨op, key, rfl, push⟩
  intro rl rr xl xr
  by_cases same : Hash160.hash160 key.data = hash
  · obtain ⟨rf, xf, check⟩ := calls.checkSigForPushes run seq size same rl rr xl xr
    obtain ⟨ri, xi⟩ := run.digestImages
    have caller := run.rvCaller.loader
    have fit := caller.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
    have images := (RV64.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
      caller.pkSmall run.rvCaller.installed).1
    obtain ⟨out, rp, ret, rbit⟩ := check.rvPath.zeroExecute check.fields.1 images ri size
    obtain ⟨last, xp, back, xbit⟩ :=
      check.xPath.zeroExecute check.fields.2.1 run.xPath seq xi size
    refine ⟨out, last, ?_, ⟨ret, back⟩, rbit, xbit⟩
    rw [ite_eq_left same]
    exact ⟨rf, xf, check, rp, xp⟩
  obtain ⟨out, last, pair⟩ := calls.rejectForPushes run seq size same rl rr xl xr
  refine ⟨out, last, ?_, ⟨pair.returned.1, pair.returned.2.1⟩, pair.verdict⟩
  rw [ite_eq_right same]
  exact pair

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
