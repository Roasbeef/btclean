import BtcLean.Impl.ISA.RV64.GetOpEntry

/-!
  # The checked RV64 reader with no output vector

  GetSigOpCount asks the reader for an opcode and the next cursor.
  No allocator or external response is needed in this mode.

  Checked claims:
  * Permissions on the full frame cover the parser scratch area.
  * The linked reader returns the Lean result on every represented suffix.
    It also restores the caller and preserves disjoint memory.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages

/-- The reader may execute, read its input, update its output fields
and use its aligned frame and guard. -/
structure ReaderAccess (perm : Permissions) (base : Word) (r : Nat → Word)
    (m : Memory) (p : Word) (n : Nat) : Prop where
  /-- The linked reader is executable. -/
  text : TextAccess perm base coreRV64GetOp.size
  /-- The relocated guard pointer is readable. -/
  cell : DataAccess perm.readable (base + 0x6b153e#64) 8
  /-- The guard value itself is readable. -/
  guard : DataAccess perm.readable (guardAddress base m) 8
  /-- The caller supplies a readable frame. -/
  read : Span perm.readable (area r).sp 112
  /-- The caller supplies a writable frame. -/
  write : Span perm.writable (area r).sp 112
  /-- The frame is naturally aligned for word accesses. -/
  aligned : (area r).sp.toNat % 8 = 0
  /-- The remaining script bytes are readable. -/
  script : Span perm.readable p n
  /-- The input cursor is readable. -/
  iter : DataAccess perm.readable (r 10) 8
  /-- The reader can advance the cursor. -/
  advance : DataAccess perm.writable (r 10) 8
  /-- The reader can publish the opcode or invalid marker. -/
  publish : DataAccess perm.writable (r 12) 4

variable {perm : Permissions} {base p : Word} {r : Nat → Word}
  {m : Memory} {bytes : List UInt8} {n : Nat}

/-- Reader permissions cover the scratch area, input and output fields. -/
theorem ReaderAccess.parse (a : ReaderAccess perm base r m p n) :
    ParseAccess perm (area r) p n :=
  ⟨a.script, a.iter, a.advance, a.publish,
    by simpa using a.read.field 0 24 (by decide),
    by simpa using a.write.field 0 24 (by decide), a.aligned⟩

/-- With null data output, every represented suffix reaches the original
caller with the Lean token result. All accesses are checked, including
the guard and saved register reloads. -/
theorem checked_getScriptOp
    (entry : (area r).Entry 112 base coreRV64GetOp m p (r 11) bytes)
    (got : DisjointRead (area r).sp 112 (base + 0x6b153e) 8)
    (guard : (area r).Clear 112 (guardAddress base m) 8)
    (access : ReaderAccess perm base r m p bytes.length)
    (link : r 1 &&& ~~~1 = r 1) (null : r 13 = 0) :
    Returns perm ⟨base, r, m⟩ (Returned r m p bytes) := by
  obtain ⟨⟨pc, t, mem⟩, start, atBody, memory, held, last, arg⟩ :=
    checkedEnter entry got guard access.cell access.guard access.write access.aligned access.text
  dsimp only at atBody memory held last arg
  subst pc mem
  rw [null] at held
  have frame := savedFrame base r m
  obtain ⟨layout, cursor⟩ := entry.layout (by decide) frame
  obtain ⟨⟨pc, regs, heap⟩, path, pos, kept, keep, result⟩ :=
    bodyWithAccess (mode := some perm) (Need.some.mpr access.text) (Need.some.mpr access.parse)
      t layout held cursor last arg
  dsimp only at pos kept keep result
  subst pc
  have same := keep.preserved (by decide : 24 ≤ 112) frame
  have leave : Returns perm ⟨base + 222, regs, heap⟩ (Left r heap (regs 10)) :=
    leaveWithAccess (mode := some perm) regs (layout.mapped keep) kept
      (same _ _ guard) link (fun h fit => entry.slot keep h fit)
      (Need.some.mpr access.text) (Need.some.mpr access.guard)
      (Need.some.mpr ⟨access.read, access.aligned⟩)
  obtain ⟨before, after, rest, ret, stepOk, dest, regsOk, memOk, valOk⟩ := leave
  refine ⟨before, after, start.trans (path.trans rest), ret, stepOk, dest,
    regsOk, memOk.symm ▸ same, ?_⟩
  rw [memOk, valOk]
  exact result

end BtcLean.Impl.ISA.RV64.GetOp
