import BtcLean.Impl.ISA.X86.GetOpExpand
import BtcLean.Impl.ISA.X86.GetOpVector

/-!
  # The x86-64 GetScriptOp with a non-null output vector

  An existing allocation suffices exactly when it can contain the data
  returned by the token parser. Otherwise the linked reader grows it.
  Only operator new and sized delete may take external steps.

  Checked claims:
  * The reader retires RET with the Lean verdict, iterator, opcode
    and output data on every represented range under the stated
    allocation contracts.
  * The reader returns the original allocation when the payload fits,
    including all failed reads, and a separate fresh buffer otherwise.
  * The caller recovers its saved registers and protected reads.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

/-- The original caller receives the token result and data, with a
fresh allocation exactly when the old capacity was insufficient. -/
def VectorResult (live readable writable : Word → Prop) (r : Nat → Word) (fs : Word)
    (m : Memory) (p old : Word) (cap : Nat) (bytes : List UInt8) (s : State) : Prop :=
  s.pc = readLE m (r 4) 8 ∧ s.fsBase = fs ∧ Restored r s.regs ∧
    Output.Retained live (area r) 88 ((area r).sp - 8) 24 (r 1) old cap m s.mem ∧
    ReadResult bytes p (readLE s.mem (r 7) 8) (readLE s.mem (r 2) 4) (s.regs 0) ∧
    if (Output.payload bytes).length ≤ cap then
      Output.Holds s.mem (r 1) old (old + word cap) (Output.payload bytes)
    else
      ∃ ptr, Heap.Fresh live readable writable old cap ptr (Output.payload bytes).length ∧
        Output.Holds s.mem (r 1) ptr (ptr + word (Output.payload bytes).length)
          (Output.payload bytes)

/-- With a separate vector, the linked reader returns the exact token
and data for every script suffix. A growing push needs the explicit
allocator responses. The return instruction is always fetched. -/
theorem returns_vector (bias : Word) (r : Nat → Word) (fs : Word) (f : Flags)
    (m : Memory) (p old finish : Word) (cap : Nat) (bytes : List UInt8)
    (live readable writable : Word → Prop) (respond : State → Option State)
    (entry : (area r).Entry 88 (bias + coreAMD64GetOpBase) coreAMD64GetOp m p (r 6) bytes)
    (space : Output.Space (area r) 88 (r 1) old cap
      (bias + coreAMD64GetOpBase) coreAMD64GetOp p bytes)
    (safe : Output.Live live (area r) 88 ((area r).sp - 8) 24
      (r 1) p bytes.length)
    (header : Output.Header m (r 1) old finish (old + word cap))
    (links : Links live (bias + coreAMD64GetOpBase) (area r).sp m)
    (newSafe : Output.Outside (area r) 88 (r 1) old cap
      (newPC (bias + coreAMD64GetOpBase)) coreAMD64OperatorNew.size)
    (delSafe : Output.Outside (area r) 88 (r 1) old cap
      (deletePC (bias + coreAMD64GetOpBase)) coreAMD64SizedDelete.size)
    (guard : Output.Protected live (area r) 88 ((area r).sp - 8) 24
      (r 1) old cap (fs + 40) 8)
    (caller : Output.Protected live (area r) 88 ((area r).sp - 8) 24
      (r 1) old cap (r 4) 8)
    (runtime : cap < (Output.payload bytes).length →
      Allocator respond live readable writable (bias + coreAMD64GetOpBase)
        (area r).sp old cap ⟨bias + coreAMD64GetOpBase, r, f, m, fs⟩) :
    Run (HeapCall (bias + coreAMD64GetOpBase) respond)
      ⟨bias + coreAMD64GetOpBase, r, f, m, fs⟩
      (VectorResult live readable writable r fs m p old cap bytes) := by
  by_cases room : (Output.payload bytes).length ≤ cap
  · obtain ⟨before, after, path, ret, stepOk, pc, fsOk, regs, same, data, result⟩ :=
      returns_withRoom bias r fs f m p old finish cap bytes entry space header room
        guard.2.2 caller.2.2
    refine ⟨before, after, Through.native path, ret, stepOk, pc, fsOk, regs,
      Output.of_preserved same, result, ?_⟩
    rw [ite_eq_left room]
    exact data
  have large := Nat.lt_of_not_le room
  obtain ⟨⟨pc, t, flags, mem, seg⟩, first, atBody, memory, segment, held, last, arg⟩ :=
    enter f entry guard.2.2.1
  dsimp only at atBody memory segment held last arg
  subst pc mem seg
  have frame := savedFrame fs r m
  obtain ⟨layout, cursor⟩ := entry.layout space.room frame
  have ready := space.savedHeader frame header
  obtain ⟨u, path, parsed⟩ :=
    parseVector (fs := fs) t flags layout held cursor last arg space.nonnull
      (space.header.away space.room) space.headerCode space.headerScript
  obtain ⟨⟨pc, regs, fl, heap, segment⟩, trace, pos, kept, segEq, keep, result, data⟩ :=
    expand (runtime large) (first.trans path) parsed layout space safe ready large
      frame links newSafe delSafe
  dsimp only at pos kept segEq keep result data
  subst pc segment
  have same := keep.retained frame space.room
  have mapped := (keep.layout space safe
    ⟨links.reader.span, links.reader.apart, layout.2.2.1⟩ layout).2.2.1
  obtain ⟨before, after, rest, ret, stepOk, dest, fsOk, regsOk, memOk, valOk⟩ :=
    leave regs fl mapped kept (same _ _ guard) (same _ _ caller)
      (fun h fit => keep.slot entry space safe h fit)
  refine ⟨before, after, trace.trans (Through.native rest), ret, stepOk, dest,
    fsOk, regsOk, ?_⟩
  rw [memOk, valOk, ite_eq_right room]
  exact ⟨same, result, data⟩

end BtcLean.Impl.ISA.X86.GetOp
