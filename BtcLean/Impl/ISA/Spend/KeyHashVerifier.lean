import BtcLean.Impl.ISA.Spend.KeyHashConstructorCheckSig
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagVerifier
import BtcLean.Impl.ISA.X86.EngineWitnessFlagVerifier

/-!
  # Both flagged btcd paths reach the legacy signature verifier

  Continue the two actual CHECKSIG calls on a matching commitment.
  The original engine flags and nil witness pointers select the
  legacy verifier. The selected signature still includes its final
  hash-type byte at this boundary.

  Checked claims:
  * Both linked newBaseSigVerifier entries receive exactly the same
    key and signature bytes in their respective ABI argument slices.
  * Both engine arguments retain the supplied flag word, selected
    input index and complete stripped transaction.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open RV64.EngineWitness (window)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token}
  {rv z rf : Btcd.RiscV.State} {x w xf : X86.State} {rl rr xl xr : Memory}

/-- At the mapped legacy verifier calls, both public keys and both
signatures come from the same input. Each receiver still carries
the original flag word and the selected transaction. -/
structure VerifierReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (sig : List UInt8) (signature key : Token)
    (rf : Btcd.RiscV.State) (xf : X86.State) (r : Btcd.RiscV.State) (g : X86.State) : Prop where
  /-- The RV64 handler calls its legacy verifier constructor. -/
  rvCall : RV64.EngineWitness.WithWitness.VerifierCall mr flags i sig signature key rf r
  /-- The x86-64 handler calls its legacy verifier constructor. -/
  xCall : X86.EngineWitness.WithWitness.VerifierCall mx flags i sig signature key xf g
  /-- Both calls reached their linked target addresses. -/
  entered : r.pc = btcdRV64NewBaseSigVerifierBase ∧ g.pc = btcdAMD64NewBaseSigVerifierBase
  /-- The key lengths and all bytes under the two actual key pointers agree. -/
  sameKey : r.regs 11 = g.regs 3 ∧
    ∀ j, j < key.data.length → r.mem (r.regs 10 + word j) = g.mem (g.regs 0 + word j)
  /-- The signature lengths and all bytes under the two signature pointers agree. -/
  sameSignature : r.regs 14 = g.regs 6 ∧
    ∀ j, j < signature.data.length → r.mem (r.regs 13 + word j) = g.mem (g.regs 7 + word j)
  /-- The receiver arguments expose the original flag word and selected input. -/
  arguments : readLE r.mem (r.regs 16 + 0) 4 = btcdFlagArgument flags ∧
    readLE g.mem (g.regs 9 + 0) 4 = btcdFlagArgument flags ∧
    readLE r.mem (r.regs 16 + 72) 8 = word i ∧ readLE g.mem (g.regs 9 + 72) 8 = word i
  /-- The embedded bodies still address all original transaction data. -/
  transaction : TxFixture.BodyAt r.mem (r.regs 16 + 8) i body ∧
    TxFixture.BodyAt g.mem (g.regs 9 + 8) i body

/-- Both actual CHECKSIG calls reach the linked legacy verifier with
the original two operands, input index, flags and transaction. -/
theorem CheckReached.invoke
    (check : CheckReached mr mx flags body i sig hash signature key rv x z w rl rr xl xr rf xf)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ r g, VerifierReached mr mx flags body i sig signature key rf xf r g := by
  have caller := run.rvCaller.loader
  have fit := caller.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have images := (RV64.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.rvCaller.installed).1
  obtain ⟨r, rp⟩ := check.rvPath.invoke check.fields.1 images seq
  obtain ⟨g, xp⟩ := check.xPath.invoke check.fields.2.1 run.digestImages.2 seq size
  refine ⟨r, g, rp, xp, ⟨rp.path.pc, xp.entry.1⟩,
    ⟨rp.path.publicKey.2.1.trans xp.words.2.1.symm, ?_⟩,
    ⟨rp.path.signatureWords.2.1.trans xp.words.2.2.2.2.1.symm, ?_⟩, ?_, ?_⟩
  · exact fun j hj => (rp.contents.1 j hj).trans (xp.contents.1 j hj).symm
  · exact fun j hj => (rp.contents.2 j hj).trans (xp.contents.2 j hj).symm
  · rw [rp.path.engine, xp.entry.2]
    exact ⟨rp.fields.argument, xp.fields.argument, rp.fields.index, xp.fields.index⟩
  rw [rp.path.engine, xp.entry.2]
  exact ⟨run.rvCaller.embedded rp.fields (RV64.EngineWitness.KeyHash.transactionKept rp.kept),
    run.xCaller.embedded xp.fields (X86.EngineWitness.KeyHash.transactionKept xp.kept)⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
