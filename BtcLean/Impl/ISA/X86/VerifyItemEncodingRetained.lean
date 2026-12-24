import BtcLean.Impl.ISA.X86.VerifyItemEncodingRelease
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagRetained

/-!
  # The encoding failure preserves both caller saves with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The saved registers, stack guard and return link survive both updates.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

/-- A read outside the interpreter scratch and error slot retains
its original value after the reader link has been pushed. -/
theorem ItemEncodingFailure.reads {a : Word} {n : Nat}
    (h : ItemEncodingFailure flags signature key ptr address array s t u)
    (gap : DisjointRead (scratchAt (sp - 8)) 4104 a n)
    (status : DisjointRead (registers 9) 4 a n) :
    readLE (storeLE 8 u.mem (sp - 8) (coreAMD64EvalScriptBase + 1438)) a n =
      readLE s.mem a n := by
  have above : DisjointRead (sp - 8) 8 a n := gap.storeField 4096 8 (by decide)
  rw [above.read_store, h.mem]
  exact h.encoding.reads _ _ (gap.storeField 3688 192 (by decide)) (fun _ => status)

/-- The interpreter's original register frame survives both encoding
and reader cleanup, for the same return address and entry registers. -/
theorem ItemEncodingFailure.retained {r : Nat → Word}
    (h : ItemEncodingFailure flags signature key ptr address array s t u)
    (caller : Eval.Retained permissions s.mem sp 0x6000 link r) :
    Eval.Retained permissions
      (storeLE 8 u.mem (sp - 8) (coreAMD64EvalScriptBase + 1438)) sp 0x6000 link r := by
  apply caller.after
  · intro off _ bound
    have fit : off.toNat + 8 ≤ 1856 := by omega
    have low := (separate (by decide) (by decide) (by decide) :
      DisjointRead (scratchAt (sp - 8)) 4104 sp 1856).field off.toNat 8 fit
    have status := (separate (by decide) (by decide) (by decide) :
      DisjointRead (registers 9) 4 sp 1856).field off.toNat 8 fit
    exact h.reads (by simpa using low) (by simpa using status)
  all_goals apply h.reads <;> exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
