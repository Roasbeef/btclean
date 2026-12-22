import BtcLean.Impl.ISA.Spend.KeyHashVerifier
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagParser
import BtcLean.Impl.ISA.X86.EngineWitnessFlagParser

/-!
  # Both flagged btcd verifiers enter the signature and key parser

  The selected key and signature cross two more linked calls. The
  parser receives the full signature, including its final hash-type
  byte. Both callers have explicit protected frames and readable slices.

  Checked claims:
  * The actual parser arguments agree on all payload bytes.
  * The matching hash-type byte is the last byte of the selected signature.
  * Each receiver still addresses the original flags, index and stripped body.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token}
  {rv z rf r : Btcd.RiscV.State} {x w xf g : X86.State} {rl rr xl xr : Memory}

/-- Both nested parsers receive the same nonempty key and full signature
together with the caller's original flag word and stripped transaction. -/
structure ParserReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (signature key : Token) (r : Btcd.RiscV.State) (g : X86.State)
    (p : Btcd.RiscV.State) (q : X86.State) : Prop where
  /-- The RV64 verifier calls the mapped parser on the same engine. -/
  rvCall : RV64.EngineWitness.WithWitness.ParserCall mr flags i signature key r p
  /-- The x86-64 verifier calls the mapped parser on the same engine. -/
  xCall : X86.EngineWitness.WithWitness.ParserCall mx flags i signature key g q
  /-- Both program counters name their actual byte parsers. -/
  entered : p.pc = btcdRV64ParseBaseSigAndPubkeyBase ∧ q.pc = btcdAMD64ParseBaseSigAndPubkeyBase
  /-- The two key arguments have the same lengths and bytes. -/
  sameKey : p.regs 11 = q.regs 3 ∧
    ∀ j, j < key.data.length → p.mem (p.regs 10 + word j) = q.mem (q.regs 0 + word j)
  /-- The two signature arguments have the same lengths and bytes. -/
  sameSignature : p.regs 14 = q.regs 6 ∧
    ∀ j, j < signature.data.length → p.mem (p.regs 13 + word j) = q.mem (q.regs 7 + word j)
  /-- The last byte of each represented slice is the selected hash type. -/
  hashType : ∃ method : UInt8, signature.data.getLast? = some method ∧
    p.mem (p.regs 13 + word signature.data.dropLast.length) = method.toBitVec ∧
    q.mem (q.regs 7 + word signature.data.dropLast.length) = method.toBitVec
  /-- The receiver arguments expose the same flags and input index. -/
  arguments : readLE p.mem (p.regs 16 + 0) 4 = btcdFlagArgument flags ∧
    readLE q.mem (q.regs 9 + 0) 4 = btcdFlagArgument flags ∧
    readLE p.mem (p.regs 16 + 72) 8 = word i ∧ readLE q.mem (q.regs 9 + 72) 8 = word i
  /-- Both embedded transaction bodies still identify all original records. -/
  transaction : TxFixture.BodyAt p.mem (p.regs 16 + 8) i body ∧
    TxFixture.BodyAt q.mem (q.regs 9 + 8) i body

/-- The two legacy calls reach the parser with the selected payloads
and the same final hash-type byte, before testing their encodings. -/
theorem VerifierReached.parse
    (calls : VerifierReached mr mx flags body i sig signature key rf xf r g)
    (check : CheckReached mr mx flags body i sig hash signature key rv x z w rl rr xl xr rf xf)
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) :
    ∃ p q, ParserReached mr mx flags body i signature key r g p q := by
  have caller := run.rvCaller.loader
  have fit := caller.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ri := (RV64.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.rvCaller.installed).1
  have xi := (X86.EngineWitness.WithWitness.installed caller.valid fit caller.sigSmall
    caller.pkSmall run.xCaller.installed).1
  obtain ⟨p, rp⟩ := calls.rvCall.parse check.rvPath ri seq
  obtain ⟨q, xp⟩ := calls.xCall.parse xi seq
  refine ⟨p, q, rp, xp, ⟨rp.path.pc, xp.entry.1⟩,
    ⟨rp.keyBytes.1.trans xp.keyBytes.1.symm, ?_⟩,
    ⟨rp.sigBytes.1.trans xp.sigBytes.1.symm, ?_⟩, ?_, ?_, ?_⟩
  · exact fun j hj => (rp.keyBytes.2.2.1 j hj).trans (xp.keyBytes.2.2.1 j hj).symm
  · exact fun j hj => (rp.sigBytes.2.2.1 j hj).trans (xp.sigBytes.2.2.1 j hj).symm
  · have positive := rp.sigBytes.2.2.2.1
    have last : signature.data.length - 1 < signature.data.length := by omega
    rw [List.length_dropLast, List.getLast?_eq_getElem?, List.getElem?_eq_getElem last]
    exact ⟨_, rfl, rp.sigBytes.2.2.1 _ last, xp.sigBytes.2.2.1 _ last⟩
  · rw [rp.engine, xp.engine]
    exact ⟨rp.fields.argument, xp.fields.argument, rp.fields.index, xp.fields.index⟩
  rw [rp.engine, xp.engine]
  exact ⟨run.rvCaller.embedded rp.fields (RV64.EngineWitness.KeyHash.transactionKept rp.kept),
    run.xCaller.embedded xp.fields (X86.EngineWitness.KeyHash.transactionKept xp.kept)⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
