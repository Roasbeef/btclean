import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerEntry
import BtcLean.Impl.ISA.X86.EvalCheckerShape
import BtcLean.Impl.ISA.X86.EvalCheckerReturn
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerSpills
import BtcLean.Impl.ISA.X86.VerifyItemCheckerData

/-!
  # The transaction checker frame inside EvalChecksig with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The six pushes and the local guard preserve all non-frame reads.
  * The saved values, canary, success byte and +716 link are readable.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All original caller data remain readable across a checker-local update. -/
theorem ItemCheckerData.retain (h : ItemCheckerData hash signature key array ptr address m)
    (frame : Scan.Framed m heap checkerSP 216) (size : hash.length = 20)
    (limit : signature.length ≤ 520) :
    ItemCheckerData hash signature key array ptr address heap :=
  h.after (fun a n low _ => frame a n (low.storeField 64 216 (by decide))) size limit

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
