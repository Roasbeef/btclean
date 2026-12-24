import BtcLean.Impl.ISA.X86.VerifySavedDestroy

/-!
  # Later iterations of the saved stack destructor

  A delete returns with the cursor at the released header. Advancing
  it by 24 selects the next header in the same array.

  Checked claims:
  * The next iteration reaches sized delete for the next payload.
  * The main stack bounds, Boolean, saved end and array size survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base sp fs src dst slot ptr : Word}

variable {finish width stop size : Word} {ok : Bool}

local macro "pairRegs " top:ident bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$top:term, $bp:term, VectorFrame.zeroAdd, VectorFrame.addZero, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])


/-- The next cursor selects the next payload and reaches sized
delete with its measured length and the original +692 link. -/
theorem dropSavedSecond (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (leave : Leaving sp src finish ok r) (start : r 14 = dst) (cursor : r 15 = slot)
    (more : slot + 24 ≠ stop) (last : readLE m (sp + 1960#64) 8 = stop)
    (bytes : readLE m (sp + 1952#64) 8 = size)
    (read : UserSpan p.readable (slot + 24) 24)
    (value : readLE m (slot + 24) 8 = ptr) (nz : ptr ≠ 0)
    (cap : readLE m (slot + 24 + 16) 8 = ptr + width)
    (target : (base + 0x2cd7f0).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 692, r, f, m, fs⟩ (fun t =>
      DeleteAt base sp fs 692 ptr width m t ∧
      t.regs 5 = sp + 2624 ∧ t.regs 13 = src ∧ t.regs 3 = finish ∧
      t.regs 12 = answer ok ∧ t.regs 14 = dst ∧ t.regs 15 = slot + 24 ∧
      readLE t.mem (sp + 1952#64) 8 = size ∧ readLE t.mem (sp + 1960#64) 8 = stop) := by
  obtain ⟨top, bp, first, final, result⟩ := leave
  x86_block mapped
  pairRegs top bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [cursor, last, ite_eq_left (by simpa using more.symm)]
  x86_block mapped
  pairRegs top bp
  rw [value, ite_eq_right (by simpa using nz)]
  refine ⟨by simpa using read.field 0 8 (by decide), ?_⟩
  x86_block mapped
  pairRegs top bp
  rw [BitVec.add_assoc] at cap
  change readLE m (slot + 40#64) 8 = ptr + width at cap
  rw [cap]
  have limit := read.field 16 8 (by decide)
  rw [BitVec.add_assoc] at limit
  refine ⟨limit, Spend.xSlot write (by decide),
    target, _, .refl, ⟨rfl, rfl, rfl, Scan.read_eight .., rfl, ?_, ?_⟩,
    bp, first, final, result, start, rfl, ?_, ?_⟩
  · change ptr + width + -ptr = width
    rw [← BitVec.sub_eq_add_neg, BitVec.add_comm ptr, BitVec.add_sub_cancel]
  · intro a k away
    exact (show DisjointRead (sp + 1864#64) 8 a k from fun i hi =>
      le_trans (by decide : 8 ≤ 104) (away i hi)).read_store _ _
  · simp (disch := decide) only [DisjointRead.read_field, bytes]
  · simp (disch := decide) only [DisjointRead.read_field, last]

end BtcLean.Impl.ISA.X86.Verify
