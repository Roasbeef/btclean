import BtcLean.Impl.ISA.X86.VerifyUnlockScanFrames

/-!
  # The checked method-one input vector

  The count return begins a finite traversal with the signing
  input between two intervals of ordinary unselected records.

  Checked claims:
  * The complete traversal ends at the output stage, preserving
    caller bytes outside its local span.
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

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {size : hash.length = 20} {work : Nat → Fin 4 → Memory} {extra : Memory}

/-- The full input loop. Each input has scratch for its two outpoint
writes, length and sequence. The selected payload has separate scratch. -/
structure InputsWritten (body : TxBody) (i : Nat) (coin : Coin) (input : TxIn)
    (hash signature : List UInt8) (size : hash.length = 20) (s out : State)
    (work : Nat → Fin 4 → Memory) (extra : Memory) : Prop where
  /-- The following inputs start at the selected sequence's actual return. -/
  path : ∃ selected, SelectedPoint body i coin input hash signature size s selected work ∧
    SelectedTail body i input hash signature size selected out work extra
  /-- The exhausted loop goes to the output stage. -/
  pc : out.pc = coreAMD64SignatureHashBase + 960
  /-- The receiver and caller survive with the full serialized input prefix. -/
  live : InputCursor body i coin hash signature body.inputs.val.length
    (inputBytes body i hash signature size body.inputs.val.length) out

/-- All input writes stay inside the original local and scratch area
bounded below by the nested CompactSize writer. -/
theorem InputsWritten.frame
    (h : InputsWritten body i coin input hash signature size s out work extra) :
    Scan.Framed s.mem out.mem (scratchAt compactLink) 4896 := by
  obtain ⟨_, point, tail⟩ := h.path
  exact fun a k gap => (tail.frame.span a k gap).trans (point.frame a k gap)

/-- The original caller's count response traverses every input for
every input scratch assignment, including the extra script write. -/
theorem CountWritten.writeInputs
    (h : CountWritten tx i hash signature s start out first second)
    (prior : VersionWritten tx i coin hash signature key ptr address array v u t d ctor back call
      scratch s)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (work : Nat → Fin 4 → Memory) (extra : Memory) :
    ∃ y, InputsWritten tx.body i coin input hash signature size out y work extra := by
  obtain ⟨atScript, point⟩ := h.selectedPoint prior limits selected size bound work
  obtain ⟨y, tail, pc, live⟩ := point.finishInputs extra
  exact ⟨y, ⟨atScript, point, tail⟩, pc, live⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
