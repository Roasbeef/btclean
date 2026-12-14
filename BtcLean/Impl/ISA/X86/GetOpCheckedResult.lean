import BtcLean.Impl.ISA.X86.GetOpResult
import BtcLean.Impl.ISA.X86.GetOpCheckedExpand

/-!
  # Checked x86-64 GetScriptOp with a non-null output vector

  An existing allocation suffices exactly when it can contain the data
  returned by the token parser. Otherwise the linked reader grows it.
  Only operator new and sized delete may take external steps.

  Checked claims:
  * The reader retires RET with the Lean verdict, iterator, opcode
    and output data on every represented range under the stated
    allocation contracts. Every native step uses one permission map.
  * The reader returns the original allocation when the payload fits,
    including all failed reads, and a separate fresh buffer otherwise.
  * The checked trace identifies the returned pointer and reaches
    sized delete only when replacing a non-null allocation.
  * The caller recovers its saved registers and protected reads.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

/-- A fitting push, a non-push or an unsuccessful read needs only checked
machine steps. Otherwise the exact allocation and any required sized
delete precede publication of the pointer in the returned header. -/
def VectorPath (perm : Permissions) (live : Word → Prop) (respond : State → Option State)
    (base sp vec old : Word) (cap n : Nat) (start before after : State) : Prop :=
  if n ≤ cap then CheckedTrace perm start before else
    ViaGrowth perm live respond base sp old cap (readLE after.mem vec 8) n start before

/-- The linked reader retires RET with the Lean result, cursor, opcode
and exact payload for every represented suffix. Each machine step is
checked, and the only external responses come from the linked helpers. -/
theorem checked_vector {perm : Permissions} (bias : Word) (r : Nat → Word) (fs : Word) (f : Flags)
    (m : Memory) (p old finish : Word) (cap : Nat) (bytes : List UInt8)
    (live : Word → Prop) (respond : State → Option State)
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
    (access : ReaderAccess perm (bias + coreAMD64GetOpBase) fs r p bytes.length)
    (buffer : BufferAccess perm (bias + coreAMD64GetOpBase) (area r).sp (r 1))
    (target : (Output.payload bytes).length ≤ cap →
      UserSpan perm.writable old (Output.payload bytes).length)
    (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (runtime : cap < (Output.payload bytes).length →
      Allocator respond live (UserPermit perm.readable) (UserPermit perm.writable)
        (bias + coreAMD64GetOpBase) (area r).sp old cap ⟨bias + coreAMD64GetOpBase, r, f, m, fs⟩) :
    ∃ before after, VectorPath perm live respond (bias + coreAMD64GetOpBase)
        (area r).sp (r 1) old cap (Output.payload bytes).length
        ⟨bias + coreAMD64GetOpBase, r, f, m, fs⟩ before after ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
      CheckedStep perm before after ∧
      VectorResult live (UserPermit perm.readable) (UserPermit perm.writable)
        r fs m p old cap bytes after := by
  have hdr := And.intro buffer.header.1 (buffer.header.2.field 8 8 (by decide))
  by_cases room : (Output.payload bytes).length ≤ cap
  · obtain ⟨before, after, path, ret, stepOk, pc, fsOk, regs, same, data, result⟩ :=
      checked_withRoom (f := f) entry space header room guard.2.2 caller.2.2 access hdr
        (target room) link
    refine ⟨before, after, ?_, ret, stepOk, pc, fsOk, regs, Output.of_preserved same, result, ?_⟩
    · rw [VectorPath, ite_eq_left room]
      exact path
    rw [ite_eq_left room]
    exact data
  have large := Nat.lt_of_not_le room
  obtain ⟨_, ⟨pc, t, flags, mem, seg⟩, first, atBody, memory, segment, held, last, arg⟩ :=
    checkedEnter (f := f) entry guard.2.2.1 access.tls access.write access.text
  dsimp only at atBody memory segment held last arg
  subst pc mem seg
  have frame := savedFrame fs r m
  obtain ⟨layout, cursor⟩ := entry.layout space.room frame
  have ready := space.savedHeader frame header
  obtain ⟨_, u, path, parsed⟩ :=
    parseVectorWithAccess (mode := some perm) (fs := fs) (Need.some.mpr access.text)
      (Need.some.mpr access.parse) (Need.some.mpr hdr) t flags layout held cursor last arg
      space.nonnull
      (space.header.away space.room) space.headerCode space.headerScript
  obtain ⟨⟨pc, regs, fl, heap, segment⟩, ptr, trace, pos, kept, segEq, keep, result, fresh, data⟩ :=
    checkedExpand (runtime large) (first.trans path) access.parse buffer parsed layout
      space safe ready large frame links newSafe delSafe
  dsimp only at pos kept segEq keep result data
  subst pc segment
  have same := keep.retained frame space.room
  have mapped := (keep.layout space safe
    ⟨links.reader.span, links.reader.apart, layout.2.2.1⟩ layout).2.2.1
  have leave : Returns perm ⟨bias + coreAMD64GetOpBase + 322, regs, fl, heap, fs⟩
      (Left r fs m heap (regs 0)) :=
    leaveWithAccess (mode := some perm) regs fl mapped kept (same _ _ guard)
      (same _ _ caller) (fun h fit => keep.slot entry space safe h fit)
      (Need.some.mpr access.text) (Need.some.mpr access.tls)
      (Need.some.mpr access.read) (Need.some.mpr link)
  obtain ⟨before, after, rest, ret, stepOk, dest, fsOk, regsOk, memOk, valOk⟩ := leave
  refine ⟨before, after, ?_, ret, stepOk, dest, fsOk, regsOk, ?_⟩
  · rw [VectorPath, ite_eq_right room, memOk, data.1.1]
    exact trace.append rest
  rw [memOk, valOk, ite_eq_right room]
  exact ⟨same, result, ptr, fresh, data⟩

end BtcLean.Impl.ISA.X86.GetOp
