import BtcLean.Impl.ISA.X86.VerifySavedPairSecond

/-!
  # Skipping the null first header of the saved x86-64 stack

  The verifier saves the two-slot end pointer before testing the
  first payload address. A null pointer advances to the next slot.

  Checked claims:
  * No delete is issued for the empty vector.
  * The second header supplies the first delete's buffer and capacity.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base sp fs src dst ptr : Word}

variable {finish width : Word} {ok : Bool}

local macro "pairRegs " top:ident bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$top:term, $bp:term, VectorFrame.zeroAdd, VectorFrame.addZero, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

/-- The first saved payload is null. The loop reaches the cursor
increment without issuing a delete, after spilling the original end. -/
theorem skipSavedNull (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (leave : Leaving sp src finish ok r) (start : r 14 = dst)
    (stop : readLE m (sp + 1928#64) 8 = dst + 48)
    (read : UserSpan p.readable dst 24) (apart : DisjointRead sp 2632 dst 24)
    (value : readLE m dst 8 = 0) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 645, r, f, m, fs⟩ (fun t =>
      t.pc = base + 692 ∧ t.fsBase = fs ∧ Leaving sp src finish ok t.regs ∧
      t.regs 14 = dst ∧ t.regs 15 = dst ∧
      t.mem = storeLE 8 m (sp + 1960#64) (dst + 48)) := by
  obtain ⟨top, bp, first, last, result⟩ := leave
  x86_block mapped
  pairRegs top bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [start, stop, ite_eq_right (by simp)]
  x86_block mapped
  pairRegs top bp
  rw [stop]
  have save := Spend.xSlot (off := 1960#64) (n := 8) write (by decide)
  refine ⟨Spend.xSlot access (by decide), save, ?_⟩
  have image := Eval.mapStore (v := dst + 48) mapped ex save
  have gap := apart.storeField 1960 8 (by decide)
  have front : DisjointRead (sp + 1960#64) 8 dst 8 := by simpa using gap.field 0 8 (by decide)
  x86_block image
  pairRegs top bp
  rw [front.read_store, value, ite_eq_left (by simp)]
  exact ⟨by simpa using read.field 0 8 (by decide), (ex.2 692 (by decide)).1,
    _, .refl, rfl, rfl,
    ⟨top, bp, first, last, result⟩, start, rfl, rfl⟩

/-- The empty slot passes without a delete. The second slot then
supplies the saved key and length for the first sized delete. -/
theorem dropSavedAfterNull (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (leave : Leaving sp src finish ok r) (start : r 14 = dst)
    (stop : readLE m (sp + 1928#64) 8 = dst + 48)
    (size : readLE m (sp + 1952#64) 8 = 48)
    (read : UserSpan p.readable dst 48) (apart : DisjointRead sp 2632 dst 48)
    (empty : readLE m dst 8 = 0)
    (value : readLE m (dst + 24) 8 = ptr) (nz : ptr ≠ 0)
    (cap : readLE m (dst + 24 + 16) 8 = ptr + width)
    (target : (base + 0x2cd7f0).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 645, r, f, m, fs⟩ (fun t =>
      DeleteAt base sp fs 692 ptr width m t ∧
      t.regs 5 = sp + 2624 ∧ t.regs 13 = src ∧ t.regs 3 = finish ∧
      t.regs 12 = answer ok ∧ t.regs 14 = dst ∧ t.regs 15 = dst + 24 ∧
      readLE t.mem (sp + 1952#64) 8 = 48 ∧ readLE t.mem (sp + 1960#64) 8 = dst + 48) := by
  obtain ⟨small, mid, skip, pc, tls, kept, baseReg, cur, same⟩ :=
    skipSavedNull (f := f) (fs := fs) mapped access write leave start stop
      (by simpa using read.field 0 24 (by decide)) (by simpa using apart.field 0 24 (by decide))
      empty ex
  have save := Spend.xSlot (off := 1960#64) (n := 8) write (by decide)
  have image : Mapped base part mid.mem := by
    rw [same]
    exact Eval.mapStore mapped ex save
  have key := (apart.storeField 1960 8 (by decide)).field 24 24 (by decide)
  have address : DisjointRead (sp + 1960#64) 8 (dst + 24) 8 := by
    simpa using key.field 0 8 (by decide)
  have limit : DisjointRead (sp + 1960#64) 8 (dst + 24 + 16) 8 := key.field 16 8 (by decide)
  have run := dropSavedSecond (stop := dst + 48) (size := 48) (f := mid.flags) (fs := mid.fsBase)
    image access write kept
    baseReg cur (by simp) (by rw [same, Scan.read_eight])
    (by rw [same]; simp (disch := decide) only [DisjointRead.read_field, size])
    (read.field 24 24 (by decide)) (by rw [same, address.read_store, value]) nz
    (by rw [same, limit.read_store, cap]) target ex
  rw [← pc] at run
  obtain ⟨_, t, path, ⟨dest, seg, rsp, ret, arg, len, frame⟩, tail⟩ := run
  refine ⟨small, t, skip.trans path, ⟨dest, seg.trans tls, rsp, ret, arg, len, ?_⟩, tail⟩
  intro a k outside
  rw [frame _ _ outside, same]
  have gap := outside.storeField 96 8 (by decide)
  rw [BitVec.add_assoc] at gap
  exact gap.read_store _ _

end BtcLean.Impl.ISA.X86.Verify
