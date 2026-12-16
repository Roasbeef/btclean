import BtcLean.Impl.ISA.X86.VerifyUnlockDigestChanges
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyReturned

/-!
  # Independent scratch for the ordinary hash writer

    The linked serializer performs a variable number of writes. An
  indexed collection gives each possible call its own memory. The
  path selects only calls reached for this input and output vector.

  Checked claims:
  * A concrete scratch selection exists even for every unvisited call site.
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

/-- Independent service memory choices for every Write and Finalize
in the ordinary method-one signing execution. -/
structure LegacyScratch where
  /-- The first Write appends the transaction version. -/
  version : Memory
  /-- The input count uses one or two writes. -/
  inputCount : Fin 2 → Memory
  /-- Per input these are the txid, vout, script length and sequence. -/
  inputs : Nat → Fin 4 → Memory
  /-- Only the selected input can submit the signing script. -/
  selected : Memory
  /-- The original output count uses one or two writes. -/
  outputCount : Fin 2 → Memory
  /-- Per output these are amount, up to two size writes and the payload. -/
  outputs : Nat → Fin 4 → Memory
  /-- The lock-time copy is independent of the following method copy. -/
  lockTime : Memory
  /-- The full four-byte method has its own reply. -/
  method : Memory
  /-- The first Finalize, digest Write and second Finalize each have a reply. -/
  passes : Fin 3 → Memory

/-- Choosing the same memory everywhere supplies a concrete family
of scratch replies across all possible input and output counts. -/
def LegacyScratch.uniform (m : Memory) : LegacyScratch :=
  ⟨m, fun _ => m, fun _ _ => m, m, fun _ => m, fun _ _ => m, m, m, fun _ => m⟩

/-- Service choices exist for every transaction. -/
theorem LegacyScratch.inhabited : Nonempty LegacyScratch := ⟨.uniform (fun _ => 0)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
