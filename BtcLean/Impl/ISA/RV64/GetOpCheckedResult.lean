import BtcLean.Impl.ISA.RV64.GetOpResult
import BtcLean.Impl.ISA.RV64.GetOpCheckedExpand

/-!
  # Core RV64 GetScriptOp with checked accesses and data output

  The exact payload length determines whether the reader may call
  operator new. The trace names the actual pointer in the returned
  header and permits a sized delete only for a non-null old pointer.

  Checked claims:
  * All represented inputs return with the exact token result and
    payload under the stated access and heap contracts.
  * A fitting payload, exhaustion or malformed input needs no runtime
    response. The guard and saved registers survive either branch.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

/-- A payload fitting the existing buffer needs only checked steps.
Otherwise the reader allocates exactly the returned payload length,
installs that allocation and releases any previous buffer. -/
def VectorPath (perm : Permissions) (live : Word → Prop) (respond : State → Option State)
    (base sp vec old : Word) (cap n : Nat) (start before after : State) : Prop :=
  if n ≤ cap then CheckedTrace perm start before else
    ViaGrowth perm live respond base sp old cap (readLE after.mem vec 8) n start before

/-- The linked reader returns the exact token verdict, opcode, cursor
and payload after checked execution. Any required heap calls reach the
pinned entries. The caller recovers its registers and protected memory. -/
theorem checked_vector {perm : Permissions} (bias : Word) (r : Nat → Word)
    (m : Memory) (p old finish : Word) (cap : Nat) (bytes : List UInt8)
    (live : Word → Prop) (respond : State → Option State)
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
    (access : ReaderAccess perm (bias + coreRV64GetOpBase) r m p bytes.length)
    (buffer : BufferAccess perm (bias + coreRV64GetOpBase) (area r).sp (r 13))
    (target : (Output.payload bytes).length ≤ cap →
      Span perm.writable old (Output.payload bytes).length)
    (runtime : cap < (Output.payload bytes).length →
      Allocator respond live perm.readable perm.writable (bias + coreRV64GetOpBase)
        (area r).sp old cap ⟨bias + coreRV64GetOpBase, r, m⟩) :
    ∃ before after, VectorPath perm live respond (bias + coreRV64GetOpBase)
        (area r).sp (r 13) old cap (Output.payload bytes).length
        ⟨bias + coreRV64GetOpBase, r, m⟩ before after ∧
      (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep perm before after ∧
      VectorResult live perm.readable perm.writable r m p old cap bytes after := by
  by_cases room : (Output.payload bytes).length ≤ cap
  · obtain ⟨before, after, path, ret, stepOk, pc, regs, same, data, result⟩ :=
      checked_withRoom entry space header room got guard.2.2 access buffer.header
        (target room) aligned
    refine ⟨before, after, ?_, ret, stepOk, pc, regs, Output.of_preserved same, result, ?_⟩
    · rw [VectorPath, ite_eq_left room]
      exact path
    rw [ite_eq_left room]
    exact data
  have large := Nat.lt_of_not_le room
  obtain ⟨⟨pc, t, mem⟩, first, atBody, memory, held, last, arg⟩ :=
    checkedEnter entry got guard.2.2.1 access.cell access.guard access.write
      access.aligned access.text
  dsimp only at atBody memory held last arg
  subst pc mem
  have frame := savedFrame (bias + coreRV64GetOpBase) r m
  obtain ⟨layout, cursor⟩ := entry.layout space.room frame
  have ready := space.savedHeader frame header
  obtain ⟨u, path, parsed⟩ :=
    parseVectorWithAccess (mode := some perm) (Need.some.mpr access.text)
      (Need.some.mpr access.parse) (Need.some.mpr buffer.header)
      t layout held cursor last arg space.nonnull
      (space.header.away space.room) space.headerCode space.headerScript
  obtain ⟨⟨pc, regs, heap⟩, ptr, trace, pos, kept, keep, result, fresh, data⟩ :=
    checkedExpand (runtime large) (first.trans path) access.parse buffer parsed layout
      space safe ready large frame links newSafe delSafe
  dsimp only at pos kept keep result data
  subst pc
  have same := keep.retained frame space.room
  have mapped := (keep.layout space safe
    ⟨links.reader.span, links.reader.apart, layout.2.2.1⟩ layout).2.2.1
  have leave : Returns perm ⟨bias + coreRV64GetOpBase + 222, regs, heap⟩
      (Left r heap (regs 10)) :=
    leaveWithAccess (mode := some perm) regs mapped kept (same _ _ guard) aligned
      (fun h fit => keep.slot entry space safe h fit) (Need.some.mpr access.text)
      (Need.some.mpr access.guard) (Need.some.mpr ⟨access.read, access.aligned⟩)
  obtain ⟨before, after, rest, ret, stepOk, dest, regsOk, memOk, valOk⟩ := leave
  refine ⟨before, after, ?_, ret, stepOk, dest, regsOk, ?_⟩
  · rw [VectorPath, ite_eq_right room, memOk, data.1.1]
    exact trace.append rest
  rw [memOk, valOk, ite_eq_right room]
  exact ⟨same, result, ptr, fresh, data⟩

end BtcLean.Impl.ISA.RV64.GetOp
