import BtcLean.Impl.ISA.X86.VerifyUnlockFindRoom

/-!
  # The comparison spill and the cursor update

  The matching arm writes the new cursor separately from the size
  spill. Neither word overlaps the saved input pointer or the bytes
  already retained in the result.

  Checked claims:
  * The comparison spill preserves both script objects and the cursor.
  * The optional cursor store preserves the complete result.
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

variable {i : Nat}

/-- A size spill preserves the live reads outside the local regions. -/
theorem FindReads.spill (m : Memory) (value : Word) :
    FindReads m (storeLE 8 m findSP value) := by
  intro a k lo _
  exact (lo.storeField 96 8 (by decide)).read_store _ _

/-- Moving the saved cursor preserves the live reads outside the helper. -/
theorem FindReads.advance (m : Memory) (value : Word) :
    FindReads m (storeLE 8 m (findSP + 72) value) := by
  intro a k _ hi
  exact (hi.storeField 48 8 (by decide)).read_store _ _

private theorem restore (locals : FindLocals m cursor bytes)
    (room : bytes.length ≤ 25) (updated : readLE heap (findSP + 72) 8 = data)
    (kept : ∀ a k, DisjointRead findSP 8 a k → DisjointRead (findSP + 72) 8 a k →
      readLE heap a k = readLE m a k) : FindLocals heap data bytes := by
  refine ⟨updated, ?_, ?_, ?_, locals.output.after ?_⟩
  · simpa (disch := apply separate <;> decide) only [kept] using locals.storage
  · simpa (disch := apply separate <;> decide) only [kept] using locals.spill
  · simpa (disch := apply separate <;> decide) only [kept] using locals.count
  intro j hj
  apply Scan.Framed.byte (a := findSP + 80) (n := 25) (sp := findSP)
    (size := 80) _ (separate (by decide) (by decide) (by decide)) (show j < 25 by omega)
  intro a k gap
  exact kept _ _ (gap.storeField 0 8 (by decide)) (gap.storeField 72 8 (by decide))

/-- The count spill changes neither the cursor nor the result. -/
theorem FindLocals.spillSize (locals : FindLocals m cursor bytes)
    (room : bytes.length ≤ 25) (value : Word) :
    FindLocals (storeLE 8 m findSP value) cursor bytes := by
  apply restore locals room
  · rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide)), locals.input]
  exact fun _ _ lo _ => lo.read_store _ _

/-- Only the cursor changes when the helper consumes a match. -/
theorem FindLocals.advance (locals : FindLocals m cursor bytes) (room : bytes.length ≤ 25)
    (value : Word) : FindLocals (storeLE 8 m (findSP + 72) value) value bytes := by
  apply restore locals room (Scan.read_eight _ _ _)
  exact fun _ _ _ hi => hi.read_store _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
