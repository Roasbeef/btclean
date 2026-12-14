import BtcLean.Impl.ISA.X86.VerifyDestroy

/-!
  # The saved stack destructor in the x86-64 verifier

  The end cursor and the allocation size occupy two adjacent
  spills. The verifier releases the saved payload before its
  24-byte element and continues at the main stack destructor.

  Checked claims:
  * The first delete receives the payload address and size one.
  * The second delete receives the saved header and size 24.
  * The verifier retains its Boolean and the main stack cursors.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {base sp fs src dst ptr : Word} {ok : Bool}

local macro "savedRegs " top:ident bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$top:term, $bp:term, VectorFrame.zeroAdd, VectorFrame.addZero, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

/-- With a single allocated item in the saved stack, the verifier
reaches sized delete for its one-byte payload. Both caller spills
and all main stack and result registers survive to the call. -/
theorem dropSavedPayload (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (leave : Leaving sp src (src + 24) ok r) (start : r 14 = dst)
    (stop : readLE m (sp + 1928#64) 8 = dst + 24)
    (size : readLE m (sp + 1952#64) 8 = 24)
    (read : UserSpan p.readable dst 24) (apart : DisjointRead sp 2632 dst 24)
    (value : readLE m dst 8 = ptr) (nz : ptr ≠ 0) (cap : readLE m (dst + 16) 8 = ptr + 1)
    (target : (base + 0x2cd7f0).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 645, r, f, m, fs⟩ (fun t =>
      DeleteAt base sp fs 692 ptr 1 m t ∧
      t.regs 5 = sp + 2624 ∧ t.regs 13 = src ∧ t.regs 3 = src + 24 ∧
      t.regs 12 = answer ok ∧ t.regs 14 = dst ∧ t.regs 15 = dst ∧
      readLE t.mem (sp + 1952#64) 8 = 24 ∧ readLE t.mem (sp + 1960#64) 8 = dst + 24) := by
  obtain ⟨top, bp, first, last, result⟩ := leave
  x86_block mapped
  savedRegs top bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [start, stop, ite_eq_right (by simp)]
  x86_block mapped
  savedRegs top bp
  rw [stop]
  have save := Spend.xSlot (off := 1960#64) (n := 8) write (by decide)
  refine ⟨Spend.xSlot access (by decide), save, ?_⟩
  have image := Eval.mapStore (v := dst + 24) mapped ex save
  have gap := apart.storeField 1960 8 (by decide)
  have front : DisjointRead (sp + 1960#64) 8 dst 8 := by simpa using gap.field 0 8 (by decide)
  x86_block image
  savedRegs top bp
  rw [front.read_store, value, ite_eq_right (by simpa using nz)]
  refine ⟨by simpa using read.field 0 8 (by decide), ?_⟩
  x86_block image
  savedRegs top bp
  have limit : DisjointRead (sp + 1960#64) 8 (dst + 16) 8 := gap.field 16 8 (by decide)
  rw [limit.read_store, cap]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide),
    target, _, .refl, ⟨rfl, rfl, rfl, Scan.read_eight .., rfl, ?_, ?_⟩,
    bp, first, last, result, start, rfl, ?_, ?_⟩
  · change ptr + 1 + -ptr = 1
    rw [← BitVec.sub_eq_add_neg, BitVec.add_comm ptr, BitVec.add_sub_cancel]
  · intro a k away
    have hi := away.storeField 96 8 (by decide)
    rw [BitVec.add_assoc] at hi
    have lo : DisjointRead (sp + 1864#64) 8 a k := fun i hi =>
      le_trans (by decide : 8 ≤ 104) (away i hi)
    exact (lo.read_store _ _).trans (hi.read_store _ _)
  · simp (disch := decide) only [DisjointRead.read_field, size]
  · simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

/-- The loop ends after one iteration and the saved header is
released with the exact size 24. The main stack cursors remain live. -/
theorem dropSavedHeader (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (leave : Leaving sp src (src + 24) ok r) (start : r 14 = dst) (cursor : r 15 = dst)
    (nz : dst ≠ 0) (size : readLE m (sp + 1952#64) 8 = 24)
    (stop : readLE m (sp + 1960#64) 8 = dst + 24)
    (target : (base + 0x2cd7f0).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 692, r, f, m, fs⟩ (fun t =>
      DeleteAt base sp fs 725 dst 24 m t ∧ t.regs 5 = sp + 2624 ∧
      t.regs 13 = src ∧ t.regs 3 = src + 24 ∧ t.regs 12 = answer ok) := by
  obtain ⟨top, bp, first, last, result⟩ := leave
  x86_block mapped
  savedRegs top bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [cursor, stop, ite_eq_right (by simp)]
  x86_block mapped
  rw [start, ite_eq_right (by simpa using nz)]
  x86_block mapped
  savedRegs top bp
  rw [size]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot write (by decide),
    target, _, .refl, ⟨rfl, rfl, rfl, Scan.read_eight .., start, rfl, ?_⟩,
    bp, first, last, result⟩
  intro a k away
  exact (show DisjointRead (sp + 1864#64) 8 a k from fun i hi =>
    le_trans (by decide : 8 ≤ 104) (away i hi)).read_store _ _

/-- After the second delete the verifier jumps to the main stack
destructor with no further writes or register changes. -/
theorem afterSavedHeader (mapped : Mapped base part m)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 725, r, f, m, fs⟩ (fun t =>
      t.pc = base + 750 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m) := by
  x86_block mapped
  exact ⟨(ex.2 750 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Verify
