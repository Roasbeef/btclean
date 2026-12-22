import BtcLean.Impl.ISA.X86.VerifySavedDestroy

/-!
  # Finishing the saved pair destructor

  After the second payload the cursor reaches the cached end.
  The nonnull saved array itself is the last backup allocation.

  Checked claims:
  * The delete request supplies the original header address and 48 bytes.
  * The caller link is +725 and the active bounds and result survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base sp fs src dst : Word}

variable {finish : Word} {ok : Bool}

local macro "pairRegs " top:ident bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$top:term, $bp:term, VectorFrame.zeroAdd, VectorFrame.addZero, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

/-- After both payloads the cursor reaches the saved end.
Sized delete receives the start and full size of the array. -/
theorem dropSavedArray (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (leave : Leaving sp src finish ok r) (start : r 14 = dst) (cursor : r 15 = dst + 24)
    (nz : dst ≠ 0) (size : readLE m (sp + 1952#64) 8 = 48)
    (stop : readLE m (sp + 1960#64) 8 = dst + 48)
    (target : (base + 0x2cd7f0).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 692, r, f, m, fs⟩ (fun t =>
      DeleteAt base sp fs 725 dst 48 m t ∧ t.regs 5 = sp + 2624 ∧
      t.regs 13 = src ∧ t.regs 3 = finish ∧ t.regs 12 = answer ok) := by
  obtain ⟨top, bp, first, last, result⟩ := leave
  x86_block mapped
  pairRegs top bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [cursor, stop, ite_eq_right (by simp [BitVec.add_assoc])]
  x86_block mapped
  rw [start, ite_eq_right (by simpa using nz)]
  x86_block mapped
  pairRegs top bp
  rw [size]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot write (by decide),
    target, _, .refl, ⟨rfl, rfl, rfl, Scan.read_eight .., start, rfl, ?_⟩,
    bp, first, last, result⟩
  intro a k away
  exact (show DisjointRead (sp + 1864#64) 8 a k from fun i hi =>
    le_trans (by decide : 8 ≤ 104) (away i hi)).read_store _ _

end BtcLean.Impl.ISA.X86.Verify
