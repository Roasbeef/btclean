import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyAllReturn

/-!
  # Every ordinary writer continuation reaches the checked digest return

    The chain uses the same original version reply to start input
  serialization and to recover the IV, stack and checker operands.
  The later stages provide their own scratch choices.

  Checked claims:
  * Every permitted first reply and all later scratch choices reach the original checker.
  * The linked path retains the selected caller and original transaction body.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {tag script lock method : Memory}

open Core.SequencePool (payload)

variable {choices : LegacyScratch} {sig pub : Script.Token} {coins : List Coin}
  {b : BtcLean.Block}

/-- Finishing from one permitted version response yields an actual
checker return for all the remaining scratch choices. -/
theorem VersionWritten.returnAll
    (version : VersionWritten tx i coin hash signature key ptr address array
      v u t d ctor back call choices.version s)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (shape : Spend.HasKeyShape key) :
    ∃ r y, LegacyAllReturn tx i input coin hash signature key size ptr address array choices
      v u t d ctor back call s r y := by
  obtain ⟨start, counted, count⟩ := version.writeCount limits selected size bound
    (choices.inputCount 0) (choices.inputCount 1)
  obtain ⟨inputs, rows⟩ := count.writeInputs version limits selected size bound
    choices.inputs choices.selected
  have src := rows.outputSource version count bound
  obtain ⟨n, wrote⟩ := rows.writeOutputCount src (choices.outputCount 0) (choices.outputCount 1)
  obtain ⟨mid, outputs, path, walk, frame, pc, live⟩ := wrote.writeOutputs choices.outputs
  have all : OutputsWritten tx.body i coin hash signature size inputs outputs
      (choices.outputCount 0) (choices.outputCount 1) choices.outputs :=
    ⟨⟨n, mid, wrote, path, walk⟩, wrote.frame.trans frame, pc, live⟩
  obtain ⟨written, tail⟩ := all.trailer choices.lockTime choices.method
  have before := tail.serializer version count rows all
  obtain ⟨r, digest⟩ :=
    tail.doubleHash (before.iv version.decision size bound) choices.passes
  obtain ⟨y, ret, mem, _, ptr, _⟩ := digest.leave version.decision before
  have changes : DigestChanges d.mem y.mem := by rw [mem]; exact digest.frame.changes before
  obtain ⟨shorter, pub⟩ := changes.operands version.decision ret bound shape
  refine ⟨r, y, version, ⟨start, counted, inputs, outputs, written, count, rows, all,
    tail, digest⟩, ret, mem, changes, shorter, pub, ?_⟩
  rw [mem, ptr]
  exact digest.digest

/-- The returned memory still contains the original checker fields
and the complete original transaction body. -/
theorem LegacyAllReturn.fields
    (h : LegacyAllReturn tx i input coin hash signature key size ptr address array choices
      v u t d ctor back call s r y) :
    Core.CheckerFields y.mem Core.Legacy.checker transaction i coin.output.value.toBitVec ∧
      BodyAt y.mem tx.body := by
  obtain ⟨_, _, _, _, _, _, _, _, _, result⟩ := h.path
  rw [h.same]
  exact result.source.fields

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
