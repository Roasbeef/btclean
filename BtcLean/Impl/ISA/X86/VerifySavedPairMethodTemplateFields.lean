import BtcLean.Impl.ISA.X86.VerifySavedPairMethodTruth

/-!
  # The P2PKH prevector and OP_DUP at the verifier

  The public verifier reads the external prevector after the
  checker has already returned. Recover all three reads from the
  same locking invocation through the deep serializer frame.

  Checked claims:
  * The header reads as size 54 with the original payload pointer.
  * That pointer still names OP_DUP after verifier frame writes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader signatureBuffer)
open VerifyWitness (sp low)
open Eval.InlineInsert

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u z back done next : State} {ok : Bool}
  [supplied : Core.CallerMemory (BitVec 64)]

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)

variable {t first earlier loop alloc : State} {items : Items} {heap : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open Core.SequencePool renaming payload → poolPayload

variable {req start main : State} {code : Word} {yes empty : Bool}

/-- The loaded 25-byte external script has the biased length,
data pointer and leading byte required by the two template helpers. -/
theorem keyHashFields {m : Memory} (source : Source hash m true)
    (size : hash.length = 20) (frame : Scan.Framed m heap sp 2632) :
    readLE heap (registers 6 + 28) 4 = word 54 ∧ readLE heap (registers 6) 8 = data ∧
      readLE heap data 1 = 118 := by
  obtain ⟨_, _, _, _, _, _, s, lock, keep⟩ := source
  have obj : ExternalAt true (registers 6) 32 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  have head : ExternalAt true data 1 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  have layout := lock.program.storage
  simp only [List.length_cons, List.length_append, size, List.length_nil] at layout
  rw [lock.call.2.2.2.2.2.2.1] at layout
  rcases layout with ⟨_, _, invalid⟩ | ⟨len, ptr⟩
  · exact absurd invalid (by decide)
  have field : ExternalAt true (registers 6 + 28) 4 :=
    ⟨obj.1.field 28 4 (by decide), obj.2.field 28 4 (by decide)⟩
  have base : ExternalAt true (registers 6) 8 :=
    ⟨obj.1.field 0 8 (by decide), obj.2.field 0 8 (by decide)⟩
  have first : s.mem data = 118 := lock.program.view.contents 0 (by simp)
  refine ⟨(frame _ _ field.1.2.2.1).trans ((keep _ _ field).trans len),
    (frame _ _ base.1.2.2.1).trans ((keep _ _ base).trans ptr), ?_⟩
  rw [frame _ _ head.1.2.2.1, keep _ _ head, Btcd.RiscV.readByte, first]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
