import BtcLean.Impl.ISA.X86.EvalLegacyFrame

/-!
  # Entering x86-64 SignatureHash in base mode

  The checker passes a zero version and a null cache in the two
  incoming stack slots. The stack guard remains outside the frame.

  Checked claims:
  * The checked prologue preserves the transaction, script, index
    and amount pointer and loads both zero arguments.
  * Its exact local stores lead to the first vector load at +87.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

variable {i : Nat}

/-- The actual pushes and local stores preserve the arguments needed
for both subsequent vector comparisons and load the base version. -/
theorem prepare (code : Mapped base coreAMD64SignatureHash s.mem)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (pc : s.pc = base) (top : s.regs 4 = sp + 792)
    (idx : s.regs 1 = word i) (fits : i < 2 ^ 32)
    (version : readLE s.mem (s.regs 4 + 8) 8 = 0)
    (cache : readLE s.mem (s.regs 4 + 16) 8 = 0)
    (read : UserSpan p.readable sp 816) (write : UserSpan p.writable sp 792)
    (tls : UserSpan p.readable (s.fsBase + 40) 8)
    (away : DisjointRead sp 792 (s.fsBase + 40) 8) :
    ∃ t, CheckedTrace p s t ∧ t.pc = base + 87 ∧ t.fsBase = s.fsBase ∧
      t.mem = saved s sp ∧ t.regs 4 = sp ∧ t.regs 15 = s.regs 2 ∧
      t.regs 14 = word i ∧ t.regs 3 = s.regs 6 ∧ t.regs 6 = 5675921253449092805 ∧
      t.regs 1 = 0 ∧ t.regs 2 = 0 ∧ t.regs 9 = s.regs 9 := by
  obtain ⟨_, u, path, next, seg, pushed, rsp, tx, index, script, inv, dest, kind, amount⟩ :=
    save (f := s.flags) (fs := s.fsBase) code ex top write
  rw [addZero, ← pc] at path
  have first : CheckedTrace p s u := path
  have frame : Scan.Framed s.mem u.mem sp 792 := pushed.symm ▸ spills_frame _ _ _
  obtain ⟨_, t, step, site, tls', stores, stack, bx, j, body, key, ver, ptr, value⟩ :=
    saveLocals (f := u.flags) (fs := u.fsBase) (Eval.preserve first code ex) ex rsp write
      (Spend.xSlot read (by decide)) (Spend.xSlot read (by decide))
      (by rw [seg]; exact tls) (by rw [seg]; exact away)
  rw [← next] at step
  rw [idx, indexLow fits] at index
  simp only [top, BitVec.add_assoc, BitVec.reduceAdd] at version cache
  have gap : DisjointRead sp 792 (sp + 800) 4 := by
    simpa using (show DisjointRead (sp + 0) 792 (sp + 800) 4 from
      DisjointRead.atOffsets sp (by decide))
  have high : DisjointRead sp 792 (sp + 808) 8 := by
    simpa using (show DisjointRead (sp + 0) 792 (sp + 808) 8 from
      DisjointRead.atOffsets sp (by decide))
  rw [frame _ _ gap] at ver
  rw [frame _ _ high] at ptr
  rw [seg, frame _ _ away, pushed, dest, index, kind, ← idx] at stores
  exact ⟨t, first.trans step, site, tls'.trans seg, stores, stack, bx.trans tx, j.trans index,
    body.trans script, key.trans inv, ver.trans (versionZero version), ptr.trans cache,
    value.trans amount⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
