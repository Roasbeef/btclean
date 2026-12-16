import BtcLean.Impl.ISA.X86.VerifyUnlockDigestWrite

/-!
  # The original SHA IV at the second pass

    The constructor and Reset use the same two constant loads. Their
  segments lie above every serializer write, including the deepest
  scratch interval of the nested output CompactSize call.

  Checked claims:
  * The whole serializer writes below the saved guard.
  * The original IV survives the count, input, output and trailer calls.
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

variable {counted written : State}

/-- The serializer starts at the ordinary method dispatch. Its deepest
scratch begins 48 bytes below the input writer's scratch, and its
receiver ends immediately below the saved guard. -/
def SerializerFrame (m heap : Memory) : Prop :=
  Scan.Framed m heap (scratchAt (countLink true)) 4944

/-- The five stages share one bounding frame from the selected
method dispatch through the last four-byte reply. -/
theorem TrailerWritten.serializer
    (h : TrailerWritten tx.body i coin hash signature size y s lock method)
    (version : VersionWritten tx i coin hash signature key ptr address array v u t d ctor back
      call scratch start)
    (count : CountWritten tx i hash signature start mid counted first second)
    (inputs : InputsWritten tx.body i coin input hash signature size counted written work extra)
    (outputs : OutputsWritten tx.body i coin hash signature size written y tag script rows) :
    SerializerFrame d.mem s.mem := by
  intro a n gap
  have outer : DisjointRead (scratchAt compactLink) 4896 a n :=
    gap.storeField 48 4896 (by decide)
  have prior : DisjointRead (scratchAt writerLink) 4832 a n :=
    gap.storeField 112 4832 (by decide)
  exact (h.frame.span _ _ outer).trans ((outputs.frame.span _ _ gap).trans
    ((inputs.frame _ _ outer).trans ((count.frame _ _ outer).trans (version.frame _ _ prior))))

/-- The original IV remains mapped in the memory reached after the
last argument. No assumption about a caller-supplied IV is required. -/
theorem SerializerFrame.iv (frame : SerializerFrame d.mem s.mem)
    (choice : LegacyDecision tx i coin hash signature key ptr address array 1 v u t d)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV s.mem := by
  let _ := Core.Legacy.caller tx i coin
  have iv := (choice.memory size bound).source.writerIV size
  exact Scan.Framed.mapped frame (separate (by decide) (by decide) (by decide)) iv

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
