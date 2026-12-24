import BtcLean.Impl.ISA.X86.VerifySavedDestroy

/-!
  # Releasing the first payload of the P2SH copy

  The verifier caches the occupied end of the saved vector
  before making the first call. The failure Boolean and the
  main stack bounds stay in callee-saved registers.

  Checked claims:
  * The first saved payload reaches sized delete with its exact size.
  * The request retains the actual main stack bounds and Boolean.
  * The saved cursor and allocation size survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base sp fs src dst ptr : Word}

variable {finish width stop size : Word} {ok : Bool}

local macro "pairRegs " top:ident bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$top:term, $bp:term, VectorFrame.zeroAdd, VectorFrame.addZero, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

/-- The first saved element reaches sized delete with
the payload length recovered from its capacity pointer. The end
cursor and array size survive in their spill slots. -/
theorem dropSavedFirst (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (leave : Leaving sp src finish ok r) (start : r 14 = dst)
    (more : dst ≠ stop) (last : readLE m (sp + 1928#64) 8 = stop)
    (bytes : readLE m (sp + 1952#64) 8 = size)
    (read : UserSpan p.readable dst 24) (apart : DisjointRead sp 2632 dst 24)
    (value : readLE m dst 8 = ptr) (nz : ptr ≠ 0) (cap : readLE m (dst + 16) 8 = ptr + width)
    (target : (base + 0x2cd7f0).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 645, r, f, m, fs⟩ (fun t =>
      DeleteAt base sp fs 692 ptr width m t ∧
      t.regs 5 = sp + 2624 ∧ t.regs 13 = src ∧ t.regs 3 = finish ∧
      t.regs 12 = answer ok ∧ t.regs 14 = dst ∧ t.regs 15 = dst ∧
      readLE t.mem (sp + 1952#64) 8 = size ∧ readLE t.mem (sp + 1960#64) 8 = stop) := by
  obtain ⟨top, bp, first, final, result⟩ := leave
  x86_block mapped
  pairRegs top bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [start, last, ite_eq_right (by simpa using more.symm)]
  x86_block mapped
  pairRegs top bp
  rw [last]
  have save := Spend.xSlot (off := 1960#64) (n := 8) write (by decide)
  refine ⟨Spend.xSlot access (by decide), save, ?_⟩
  have image := Eval.mapStore (v := stop) mapped ex save
  have gap := apart.storeField 1960 8 (by decide)
  have front : DisjointRead (sp + 1960#64) 8 dst 8 := by simpa using gap.field 0 8 (by decide)
  x86_block image
  pairRegs top bp
  rw [front.read_store, value, ite_eq_right (by simpa using nz)]
  refine ⟨by simpa using read.field 0 8 (by decide), ?_⟩
  x86_block image
  pairRegs top bp
  have limit : DisjointRead (sp + 1960#64) 8 (dst + 16) 8 := gap.field 16 8 (by decide)
  rw [limit.read_store, cap]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide),
    target, _, .refl, ⟨rfl, rfl, rfl, Scan.read_eight .., rfl, ?_, ?_⟩,
    bp, first, final, result, start, rfl, ?_, ?_⟩
  · change ptr + width + -ptr = width
    rw [← BitVec.sub_eq_add_neg, BitVec.add_comm ptr, BitVec.add_sub_cancel]
  · intro a k away
    have hi := away.storeField 96 8 (by decide)
    rw [BitVec.add_assoc] at hi
    have lo : DisjointRead (sp + 1864#64) 8 a k := fun i hi =>
      le_trans (by decide : 8 ≤ 104) (away i hi)
    exact (lo.read_store _ _).trans (hi.read_store _ _)
  · simp (disch := decide) only [DisjointRead.read_field, bytes]
  · simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

end BtcLean.Impl.ISA.X86.Verify
