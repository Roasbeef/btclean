import BtcLean.Impl.ISA.X86.GetOpNull
import BtcLean.Impl.ISA.X86.GetOpRoom
import BtcLean.Impl.ISA.Core.VectorFrame

/-!
  # The full x86-64 reader with room in the caller's vector

  When the vector has room for the returned token data the linked
  reader needs no runtime calls. The guard and caller saves survive
  the vector, cursor, opcode and scratch stores.

  Checked claims:
  * For every represented suffix with enough capacity for the result,
    the linked reader retires RET with the parser verdict and outputs.
  * It restores the caller, retains the allocation and preserves reads
    outside its stack frame and output regions.
  * A supplied map checks each access from the first push through RET.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

/-- The caller recovers the parser result, the output bytes in the
original allocation and all disjoint reads. -/
def ReturnedWithRoom (r : Nat → Word) (fs : Word) (m : Memory) (p buf : Word) (cap : Nat)
    (bytes : List UInt8) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧ Restored r t.regs ∧
    Output.Preserved (area r) 88 (r 1) buf cap m t.mem ∧
    Output.Holds t.mem (r 1) buf (buf + word cap) (Output.payload bytes) ∧
    ReadResult bytes p (readLE t.mem (r 7) 8) (readLE t.mem (r 2) 4) (t.regs 0)

/-- At every load bias, with a separate vector large enough for the
returned data, the reader returns the exact result and payload from
Token.read. A failure leaves an empty vector. -/
theorem returns_withRoom (bias : Word) (r : Nat → Word) (fs : Word) (f : Flags)
    (m : Memory) (p buf finish : Word) (cap : Nat) (bytes : List UInt8)
    (entry : (area r).Entry 88 (bias + coreAMD64GetOpBase) coreAMD64GetOp m p (r 6) bytes)
    (space : Output.Space (area r) 88 (r 1) buf cap
      (bias + coreAMD64GetOpBase) coreAMD64GetOp p bytes)
    (header : Output.Header m (r 1) buf finish (buf + word cap))
    (room : (Output.payload bytes).length ≤ cap)
    (guard : Output.Outside (area r) 88 (r 1) buf cap (fs + 40) 8)
    (caller : Output.Outside (area r) 88 (r 1) buf cap (r 4) 8) :
    Finishes ⟨bias + coreAMD64GetOpBase, r, f, m, fs⟩
      (ReturnedWithRoom r fs m p buf cap bytes) := by
  obtain ⟨⟨pc, t, flags, mem, seg⟩, first, atBody, memory, segment, held, last, arg⟩ :=
    enter f entry guard.1
  dsimp only at atBody memory segment held last arg
  subst pc mem seg
  have frame := savedFrame fs r m
  obtain ⟨layout, cursor⟩ := entry.layout (by decide) frame
  have ready := space.savedHeader frame header
  obtain ⟨⟨pc, regs, fl, heap, segment⟩, path, pos, kept, segEq, keep, data, result⟩ :=
    bodyWithRoom (fs := fs) t flags layout space ready room held cursor last arg
  dsimp only at pos kept segEq keep data result
  subst pc segment
  have same := space.preserved frame keep
  have mapped := (space.layout layout keep).2.2.1
  obtain ⟨before, after, rest, ret, stepOk, dest, fsOk, regsOk, memOk, valOk⟩ :=
    leave regs fl mapped kept (same _ _ guard) (same _ _ caller)
      (fun h fit => space.slot entry keep h fit)
  refine ⟨before, after, first.trans (path.trans rest), ret, stepOk, dest,
    fsOk, regsOk, ?_⟩
  rw [memOk, valOk]
  exact ⟨same, data, result⟩

/-- With enough room in the caller's vector, every represented suffix
returns the Lean result and exact payload without a runtime call.
The permission map checks all accesses through the return to the caller. -/
theorem checked_withRoom {perm : Permissions} {base fs : Word} {r : Nat → Word} {f : Flags}
    {m : Memory} {p buf finish : Word} {cap : Nat} {bytes : List UInt8}
    (entry : (area r).Entry 88 base coreAMD64GetOp m p (r 6) bytes)
    (space : Output.Space (area r) 88 (r 1) buf cap base coreAMD64GetOp p bytes)
    (header : Output.Header m (r 1) buf finish (buf + word cap))
    (room : (Output.payload bytes).length ≤ cap)
    (guard : Output.Outside (area r) 88 (r 1) buf cap (fs + 40) 8)
    (caller : Output.Outside (area r) 88 (r 1) buf cap (r 4) 8)
    (access : ReaderAccess perm base fs r p bytes.length)
    (hdr : UserSpan perm.readable (r 1) 24 ∧ UserSpan perm.writable (r 1 + 8) 8)
    (target : UserSpan perm.writable buf (Output.payload bytes).length)
    (link : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    Returns perm ⟨base, r, f, m, fs⟩ (ReturnedWithRoom r fs m p buf cap bytes) := by
  obtain ⟨_, ⟨pc, t, flags, mem, seg⟩, first, atBody, memory, segment, held, last, arg⟩ :=
    checkedEnter (f := f) entry guard.1 access.tls access.write access.text
  dsimp only at atBody memory segment held last arg
  subst pc mem seg
  have frame := savedFrame fs r m
  obtain ⟨layout, cursor⟩ := entry.layout (by decide) frame
  have ready := space.savedHeader frame header
  obtain ⟨_, ⟨pc, regs, fl, heap, segment⟩, path, pos, kept, segEq, keep, data, result⟩ :=
    bodyWithAccessAndRoom (mode := some perm) (fs := fs) (Need.some.mpr access.text)
      (Need.some.mpr ⟨access.parse, hdr, target⟩) t flags layout space ready room
      held cursor last arg
  dsimp only at pos kept segEq keep data result
  subst pc segment
  have same := space.preserved frame keep
  have mapped := (space.layout layout keep).2.2.1
  have leave : Returns perm ⟨base + 322, regs, fl, heap, fs⟩ (Left r fs m heap (regs 0)) :=
    leaveWithAccess (mode := some perm) regs fl mapped kept (same _ _ guard) (same _ _ caller)
      (fun h fit => space.slot entry keep h fit) (Need.some.mpr access.text)
      (Need.some.mpr access.tls) (Need.some.mpr access.read) (Need.some.mpr link)
  obtain ⟨before, after, rest, ret, stepOk, dest, fsOk, regsOk, memOk, valOk⟩ := leave
  refine ⟨before, after, first.trans (path.trans rest), ret, stepOk, dest,
    fsOk, regsOk, ?_⟩
  rw [memOk, valOk]
  exact ⟨same, data, result⟩

end BtcLean.Impl.ISA.X86.GetOp
