import BtcLean.Impl.ISA.RV64.GetOpExpand
import BtcLean.Impl.ISA.RV64.GetOpVector

/-!
  # The RV64 GetScriptOp with a non-null output vector

  An existing allocation suffices exactly when it can contain the data
  returned by the token parser. Otherwise the linked reader grows it.
  Only operator new and sized delete may take external steps.

  Checked claims:
  * The reader retires C.JR x1 with the Lean verdict, iterator, opcode
    and output data on every represented range under the stated
    allocation contracts.
  * The reader returns the original allocation when the payload fits,
    including all failed reads, and a separate fresh buffer otherwise.
  * The caller recovers its saved registers and protected reads.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

/-- A run admitting mapped calls and retiring a two-byte C.JR x1. -/
abbrev RunC := WithCalls step (fun s => readLE s.mem s.pc 2 = 0x8082)

/-- The original caller receives the token result and data, with a
fresh allocation exactly when the old capacity was insufficient. -/
def VectorResult (live readable writable : Word → Prop) (r : Nat → Word)
    (m : Memory) (p old : Word) (cap : Nat) (bytes : List UInt8) (s : State) : Prop :=
  s.pc = r 1 ∧ Restored r s.regs ∧
    Output.Retained live (area r) 112 (area r).sp 16 (r 13) old cap m s.mem ∧
    ReadResult bytes p (readLE s.mem (r 10) 8) (readLE s.mem (r 12) 4) (s.regs 10) ∧
    if (Output.payload bytes).length ≤ cap then
      Output.Holds s.mem (r 13) old (old + word cap) (Output.payload bytes)
    else
      ∃ ptr, Heap.Fresh live readable writable old cap ptr (Output.payload bytes).length ∧
        Output.Holds s.mem (r 13) ptr (ptr + word (Output.payload bytes).length)
          (Output.payload bytes)

/-- With a separate vector, the linked reader returns the exact token
and data for every script suffix. A growing push needs the explicit
allocator responses. The return instruction is always fetched. -/
theorem returns_vector (bias : Word) (r : Nat → Word)
    (m : Memory) (p old finish : Word) (cap : Nat) (bytes : List UInt8)
    (live readable writable : Word → Prop) (respond : State → Option State)
    (entry : (area r).Entry 112 (bias + coreRV64GetOpBase) coreRV64GetOp m p (r 11) bytes)
    (space : Output.Space (area r) 112 (r 13) old cap
      (bias + coreRV64GetOpBase) coreRV64GetOp p bytes)
    (safe : Output.Live live (area r) 112 (area r).sp 16
      (r 13) p bytes.length)
    (header : Output.Header m (r 13) old finish (old + word cap))
    (links : Links live (bias + coreRV64GetOpBase) (area r).sp m)
    (newSafe : Output.Outside (area r) 112 (r 13) old cap
      (newPC (bias + coreRV64GetOpBase)) coreRV64OperatorNew.size)
    (delSafe : Output.Outside (area r) 112 (r 13) old cap
      (deletePC (bias + coreRV64GetOpBase)) coreRV64SizedDelete.size)
    (guard : Output.Protected live (area r) 112 (area r).sp 16
      (r 13) old cap (guardAddress (bias + coreRV64GetOpBase) m) 8)
    (got : DisjointRead (area r).sp 112 (bias + coreRV64GetOpBase + 0x6b153e) 8)
    (aligned : r 1 &&& ~~~1 = r 1)
    (runtime : cap < (Output.payload bytes).length →
      Allocator respond live readable writable (bias + coreRV64GetOpBase)
        (area r).sp old cap ⟨bias + coreRV64GetOpBase, r, m⟩) :
    RunC (HeapCall (bias + coreRV64GetOpBase) respond)
      ⟨bias + coreRV64GetOpBase, r, m⟩
      (VectorResult live readable writable r m p old cap bytes) := by
  by_cases room : (Output.payload bytes).length ≤ cap
  · obtain ⟨before, after, path, ret, stepOk, pc, regs, same, data, result⟩ :=
      returns_withRoom bias r m p old finish cap bytes entry space header room
        got guard.2.2 aligned
    refine ⟨before, after, Through.native path, ret, stepOk, pc, regs,
      Output.of_preserved same, result, ?_⟩
    rw [ite_eq_left room]
    exact data
  have large := Nat.lt_of_not_le room
  obtain ⟨⟨pc, t, mem⟩, first, atBody, memory, held, last, arg⟩ :=
    enter entry got guard.2.2.1
  dsimp only at atBody memory held last arg
  subst pc mem
  have frame := savedFrame (bias + coreRV64GetOpBase) r m
  obtain ⟨layout, cursor⟩ := entry.layout space.room frame
  have ready := space.savedHeader frame header
  obtain ⟨u, path, parsed⟩ :=
    parseVector t layout held cursor last arg space.nonnull
      (space.header.away space.room) space.headerCode space.headerScript
  obtain ⟨⟨pc, regs, heap⟩, trace, pos, kept, keep, result, data⟩ :=
    expand (runtime large) (first.trans path) parsed layout space safe ready large
      frame links newSafe delSafe
  dsimp only at pos kept keep result data
  subst pc
  have same := keep.retained frame space.room
  have mapped := (keep.layout space safe
    ⟨links.reader.span, links.reader.apart, layout.2.2.1⟩ layout).2.2.1
  obtain ⟨before, after, rest, ret, stepOk, dest, regsOk, memOk, valOk⟩ :=
    leave regs mapped kept (same _ _ guard) aligned
      (fun h fit => keep.slot entry space safe h fit)
  refine ⟨before, after, trace.trans (Through.native rest), ret, stepOk, dest,
    regsOk, ?_⟩
  rw [memOk, valOk, ite_eq_right room]
  exact ⟨same, result, data⟩

end BtcLean.Impl.ISA.RV64.GetOp
