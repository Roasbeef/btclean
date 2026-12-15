import BtcLean.Impl.ISA.X86.VerifyUnlockFindKept

/-!
  # Appending the exact original script bytes

  A fragment is measured between the old input pointer and
  the current cursor. Its bytes come from the original script
  before either counter or destination pointer was stored.

  Checked claims:
  * The data area now contains the prior output followed by that fragment.
  * The cursor and output storage pointer survive the frame writes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

/-- The retained result appends precisely the input bytes, including
any length prefix, and leaves the current input cursor unchanged. -/
theorem FindShift.append {i : Nat}
    (moved : FindShift (scriptCode + word i) bytes.length frag.length s stub back)
    (copied : FindRetained back (scriptCode + word i) bytes.length frag.length heap)
    (room : bytes.length + frag.length ≤ 25) (within : i + frag.length ≤ 25)
    (locals : FindLocals s.mem cursor bytes)
    (input : Core.ScriptRange s.mem (scriptCode + word i) cursor frag) :
    FindLocals heap cursor (bytes ++ frag) := by
  have out := copied.frame room
  have old := moved.range (k := 28) locals.output
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) (by omega)
  have low : DisjointRead (findSP - 8) 20 scriptCode 25 :=
    separate (by decide) (by decide) (by decide)
  have high : DisjointRead (findSP + 108) 4 scriptCode 25 :=
    separate (by decide) (by decide) (by decide)
  have src := moved.range input (low.field i _ within) (high.field i _ within) (Nat.le_refl _)
  have both := moved.sizes copied room
  constructor
  · rw [out _ _ (separate (by decide) (by decide) (by decide)),
      moved.read _ _ (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))]
    exact locals.input
  · rw [out _ _ (separate (by decide) (by decide) (by decide)),
      moved.read _ _ (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))]
    exact locals.storage
  · rw [List.length_append]
    exact both.1
  · rw [List.length_append]
    exact both.2
  apply Core.Copy.Prefix.appendRange copied old src
  · rw [List.length_append]
    exact lt_of_le_of_lt (Nat.add_le_add_left room _) (by decide)
  rw [List.length_append]
  omega

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
