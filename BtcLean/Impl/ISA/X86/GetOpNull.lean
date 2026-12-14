import BtcLean.Impl.ISA.X86.GetOpChecked

/-!
  # The checked x86-64 reader with no output vector

  GetSigOpCount requests an opcode and the next cursor. With a null
  vector argument the reader needs no allocator or external response.
  The readable stack extends one word beyond the writable frame to
  include the return address.

  Checked claims:
  * The linked reader checks every fetch, load, store and control transfer
    through RET for any represented suffix, including exhausted input,
    truncated length fields and short payloads.
  * The caller recovers its saved registers and the Lean read result.
    Memory outside the frame, cursor and opcode field stays unchanged.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The reader may execute, use its frame and guard, read the return
address and access the script and output fields. -/
structure ReaderAccess (perm : Permissions) (base fs : Word) (r : Nat → Word)
    (p : Word) (n : Nat) : Prop where
  /-- The linked reader is executable. -/
  text : UserSpan perm.executable base coreAMD64GetOp.size
  /-- The thread's stack guard is readable. -/
  tls : UserSpan perm.readable (fs + 40) 8
  /-- The caller supplies a readable frame and return address. -/
  read : UserSpan perm.readable (area r).sp 96
  /-- The reader may save registers and the guard in its frame. -/
  write : UserSpan perm.writable (area r).sp 88
  /-- The parser can read the script and access its output fields. -/
  parse : ParseAccess perm (area r) p n

/-- With a null vector the linked reader returns to the original caller
with the Lean token result on every represented suffix. The permission
map checks the entire path from entry through RET. -/
theorem checked_getScriptOp {perm : Permissions} {base p fs : Word} {r : Nat → Word}
    {f : Flags} {m : Memory} {bytes : List UInt8}
    (entry : (area r).Entry 88 base coreAMD64GetOp m p (r 6) bytes)
    (guard : (area r).Clear 88 (fs + 40) 8) (caller : (area r).Clear 88 (r 4) 8)
    (access : ReaderAccess perm base fs r p bytes.length)
    (target : (readLE m (r 4) 8).toNat < 2 ^ 47) (null : r 1 = 0) :
    Returns perm ⟨base, r, f, m, fs⟩ (Returned r fs m p bytes) := by
  obtain ⟨_, ⟨pc, t, flags, mem, seg⟩, start, atBody, memory, segment, held, last, arg⟩ :=
    checkedEnter (f := f) entry guard access.tls access.write access.text
  dsimp only at atBody memory segment held last arg
  subst pc mem seg
  rw [null] at held arg
  have frame := savedFrame fs r m
  obtain ⟨layout, cursor⟩ := entry.layout (by decide) frame
  obtain ⟨_, ⟨pc, regs, fl, heap, segment⟩, path, pos, kept, segEq, keep, result⟩ :=
    bodyWithAccess (mode := some perm) (fs := fs) (Need.some.mpr access.text)
      (Need.some.mpr access.parse) t flags layout held cursor last arg
  dsimp only at pos kept segEq keep result
  subst pc segment
  have same := keep.preserved (by decide : 24 ≤ 88) frame
  have leave : Returns perm ⟨base + 322, regs, fl, heap, fs⟩ (Left r fs m heap (regs 0)) :=
    leaveWithAccess (mode := some perm) regs fl (layout.mapped keep) kept
      (same _ _ guard) (same _ _ caller) (fun h fit => entry.slot keep h fit)
      (Need.some.mpr access.text) (Need.some.mpr access.tls)
      (Need.some.mpr access.read) (Need.some.mpr target)
  obtain ⟨before, after, rest, ret, stepOk, dest, fsOk, regsOk, memOk, valOk⟩ := leave
  refine ⟨before, after, start.trans (path.trans rest), ret, stepOk, dest,
    fsOk, regsOk, memOk.symm ▸ same, ?_⟩
  rw [memOk, valOk]
  exact result

end BtcLean.Impl.ISA.X86.GetOp
