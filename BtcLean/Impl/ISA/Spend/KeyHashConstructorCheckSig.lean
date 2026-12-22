import BtcLean.Impl.ISA.Spend.KeyHashConstructorDigest
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagCheckSig
import BtcLean.Impl.ISA.X86.EngineWitnessFlagCheckSig

/-!
  # Both flagged btcd executions reach CHECKSIG on a match

  The original constructors and digest continuations determine both
  comparisons. On equality each Step reaches the last locking opcode
  with its own two original stack items. No signature result is assumed.

  Checked claims:
  * An empty signature reaches CHECKSIG on a matching hash.
  * The checked dispatches reach both mapped opcodeCheckSig handlers.
  * Both engines retain the original flags, index and stripped body.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open RV64.EngineWitness (window)
open SpendImages

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {rv r z : Btcd.RiscV.State} {x g w : X86.State}
  {r₁ r₂ r₃ x₁ x₂ x₃ : Memory}

/-- Both CHECKSIG handlers have their executable text, saved return
links and two original operands. The supplied flag word remains live. -/
structure CheckReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (sig hash : List UInt8) (signature key : Token)
    (rv : Btcd.RiscV.State) (x : X86.State) (z : Btcd.RiscV.State) (w : X86.State)
    (rl rr xl xr : Memory) (rf : Btcd.RiscV.State) (xf : X86.State) : Prop where
  /-- The checked RV64 comparison and dispatch use the original engine. -/
  rvPath : RV64.EngineWitness.WithWitness.ReachedCheckSig mr flags i sig hash signature key
    rv z rl rr rf
  /-- The checked x86-64 comparison and dispatch use the original engine. -/
  xPath : X86.EngineWitness.WithWitness.ReachedCheckSig mx sig hash signature key x w xl xr xf
  /-- The reached PCs name the two linked CHECKSIG handlers. -/
  entered : rf.pc = btcdRV64OpcodeCheckSigBase ∧ xf.pc = btcdAMD64OpcodeCheckSigBase
  /-- The two engines have charged the same four operations. -/
  charged : readLE rf.mem (window 0 + 376) 8 = 4 ∧ readLE xf.mem (window 0 + 376) 8 = 4
  /-- Both engines retain the constructor arguments and the same stripped transaction. -/
  fields : ConstructorView mr rf.mem flags i ∧ ConstructorView mx xf.mem flags i ∧
    TxFixture.BodyAt rf.mem (window 0 + 8) i body ∧ TxFixture.BodyAt xf.mem (window 0 + 8) i body

/-- A matching commitment reaches the two measured CHECKSIG
entries with the actual first item and key. -/
theorem DigestReached.checkSigInitial
    (calls : DigestReached mr mx flags body i sig hash signature key rv x r g
      r₁ r₂ r₃ x₁ x₂ x₃ z w)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : InitialPushSequence sig [signature, key]) (size : hash.length = 20)
    (same : Hash160.hash160 key.data = hash) :
    ∀ rl rr xl xr, ∃ rf xf,
      CheckReached mr mx flags body i sig hash signature key rv x z w rl rr xl xr rf xf := by
  obtain ⟨ri, xi⟩ := run.digestImages
  obtain ⟨_, push⟩ := calls.rvHash.push run.rvPath ri size
  obtain ⟨_, _, _, _, rc⟩ := push.compare run.rvPath ri size
  obtain ⟨_, _, _, _, _, xc⟩ := calls.xHash.compareInitial run.xPath xi seq size
  intro rl rr xl xr
  obtain ⟨rf, rp⟩ := rc.checkSig ri size same rl rr
  obtain ⟨xf, xp⟩ := xc.checkSigInitial calls.xHash run.xPath xi seq size same xl xr
  have rvFields := run.rvPath.view.after rp.fixed
  have xFields := run.xPath.view.after xp.fixed
  exact ⟨rf, xf, rp, xp, ⟨rp.entry.1, xp.entry.1⟩, ⟨rp.entry.2.2, xp.entry.2.2⟩,
    rvFields, xFields,
    run.rvCaller.embedded rvFields (RV64.EngineWitness.KeyHash.transactionKept rp.kept),
    run.xCaller.embedded xFields (X86.EngineWitness.KeyHash.transactionKept xp.kept)⟩

/-- Equality takes the two actual hash returns to CHECKSIG for every
choice of the verification helper scratch parameters. -/
theorem DigestReached.checkSig
    (calls : DigestReached mr mx flags body i sig hash signature key rv x r g
      r₁ r₂ r₃ x₁ x₂ x₃ z w)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20)
    (same : Hash160.hash160 key.data = hash) :
    ∀ rl rr xl xr, ∃ rf xf,
      CheckReached mr mx flags body i sig hash signature key rv x z w rl rr xl xr rf xf := by
  exact DigestReached.checkSigInitial calls run (.inl seq) size same

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
