import BtcLean.Impl.ISA.X86.VerifyPublish
import BtcLean.Impl.ISA.X86.VerifyReturn
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # Sized delete calls in the x86-64 verifier

  The main array holds 24-byte vector headers. Each nonnull payload
  is released before the array. The singleton proofs use the same
  checked blocks as the longer traversal.

  Checked claims:
  * Each call reaches the linked sized delete with the original
    pointer and its allocation size.
  * Both links, frame writes and saved result registers are checked.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {f : Flags}
  {base sp fs buf fresh cap : Word} {ok : Bool}

/-- Both calls use a relative displacement to the linked sized delete. -/
theorem releaseLocation (bias : Word) :
    bias + coreAMD64VerifyScriptBase + 0x2cd7f0 = bias + coreAMD64SizedDeleteBase := by
  rw [BitVec.add_assoc]
  rfl

/-- The main vector with one allocated element has its capacity pointer
at the end of the first element. -/
theorem singleLimit
    (h : Core.Output.Header m (sp + 1984#64) fresh (fresh + 24) (fresh + 24)) :
    readLE m (sp + 2000#64) 8 = fresh + 24 := by
  have cap := h.2.2
  rw [BitVec.add_assoc] at cap
  exact cap

/-- The verifier loads the first element pointer. A null pointer skips
the payload release. The loop retains the result and main stack bounds. -/
theorem destroyFirst {stop : Word} (mapped : Mapped base part m)
    (leave : Leaving sp fresh stop ok r) (more : fresh ≠ stop)
    (read : UserSpan p.readable fresh 24)
    (value : readLE m fresh 8 = buf) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 750, r, f, m, fs⟩ (fun t =>
      t.pc = (if buf = 0 then base + 798 else base + 776) ∧ t.fsBase = fs ∧ t.mem = m ∧
      Leaving sp fresh stop ok t.regs ∧ t.regs 14 = fresh ∧ t.regs 7 = buf) := by
  obtain ⟨top, bp, start, last, yes⟩ := leave
  x86_block mapped
  rw [start, last, ite_eq_right (by simpa using more)]
  x86_block mapped
  simp only [VectorFrame.zeroAdd, VectorFrame.addZero, value, beq_iff_eq]
  have pc : (if buf = 0 then base + 798 else base + 776).toNat < 2 ^ 47 := by
    split
    · exact (ex.2 798 (by decide +kernel)).1
    · exact (ex.2 776 (by decide +kernel)).1
  exact ⟨by simpa using read.field 0 8 (by decide), pc, _, .refl, rfl, rfl, rfl,
    ⟨top, bp, start, last, yes⟩, rfl, rfl⟩

/-- The verifier loads the first element pointer. A null pointer skips
the payload release. The loop retains the result and main stack bounds. -/
theorem destroyOne (mapped : Mapped base part m)
    (leave : Leaving sp fresh (fresh + 24) ok r) (read : UserSpan p.readable fresh 24)
    (value : readLE m fresh 8 = buf) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 750, r, f, m, fs⟩ (fun t =>
      t.pc = (if buf = 0 then base + 798 else base + 776) ∧ t.fsBase = fs ∧ t.mem = m ∧
      Leaving sp fresh (fresh + 24) ok t.regs ∧ t.regs 14 = fresh ∧ t.regs 7 = buf) :=
  destroyFirst mapped leave (by simp) read value ex

/-- The saved state, address, length and pushed return word at a sized
delete request. The link and spill are in a 104-byte caller region. -/
def DeleteAt (base sp fs link ptr size : Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 0x2cd7f0 ∧ t.fsBase = fs ∧ t.regs 4 = sp + 1864 ∧
  readLE t.mem (sp + 1864#64) 8 = base + link ∧ t.regs 7 = ptr ∧ t.regs 6 = size ∧
  Framed m t.mem (sp + 1864#64) 104

private theorem spill {off val : Word} (lo : 1864 ≤ off.toNat) (hi : off.toNat + 8 ≤ 1968)
    (prev : Framed m heap (sp + 1864#64) 104) :
    Framed m (storeLE 8 heap (sp + off) val) (sp + 1864#64) 104 := by
  have eq : sp + off = sp + 1864#64 + (off - 1864#64) := by
    rw [BitVec.add_assoc, BitVec.add_comm 1864#64, BitVec.sub_add_cancel]
  rw [eq]
  apply Framed.write _ prev
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

local macro "normLeave " top:ident bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$top:term, $bp:term, VectorFrame.zeroAdd, VectorFrame.addZero, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

/-- A present payload reaches sized delete with the byte count obtained
from its capacity pointer. The caller saves the verdict across the call. -/
theorem dropPayloadAt {stop item : Word} (mapped : Mapped base part m)
    (write : UserSpan p.writable sp 2632) (leave : Leaving sp fresh stop ok r)
    (atItem : r 14 = item) (arg : r 7 = buf)
    (read : UserSpan p.readable item 24) (limit : readLE m (item + 16) 8 = buf + cap)
    (target : (base + 0x2cd7f0).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 776, r, f, m, fs⟩ (fun t =>
      DeleteAt base sp fs 798 buf cap m t ∧
      t.regs 5 = sp + 2624 ∧ t.regs 13 = fresh ∧ t.regs 3 = stop ∧
      t.regs 12 = answer ok ∧ t.regs 14 = item) := by
  obtain ⟨top, bp, start, last, yes⟩ := leave
  x86_block mapped
  normLeave top bp
  rw [atItem, limit]
  have save := Spend.xSlot (off := 1960#64) (n := 8) write (by decide)
  refine ⟨Spend.xSlot read (by decide), save, ?_⟩
  have image := Eval.mapStore (v := buf + cap) mapped ex save
  x86_block image
  normLeave top bp
  refine ⟨Spend.xSlot write (by decide), target, _, .refl,
    ⟨rfl, rfl, rfl, Scan.read_eight .., arg, ?_, ?_⟩, bp, start, last, yes, atItem⟩
  · dsimp only
    rw [arg, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.add_comm buf,
      BitVec.add_sub_cancel]
    rfl
  · exact spill (by decide) (by decide) (spill (by decide) (by decide) (fun _ _ _ => rfl))

/-- A present payload reaches sized delete with the byte count obtained
from its capacity pointer. The caller saves the verdict across the call. -/
theorem dropPayload (mapped : Mapped base part m)
    (write : UserSpan p.writable sp 2632) (leave : Leaving sp fresh (fresh + 24) ok r)
    (atItem : r 14 = fresh) (arg : r 7 = buf)
    (read : UserSpan p.readable fresh 24) (limit : readLE m (fresh + 16) 8 = buf + cap)
    (target : (base + 0x2cd7f0).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 776, r, f, m, fs⟩ (fun t =>
      DeleteAt base sp fs 798 buf cap m t ∧
      t.regs 5 = sp + 2624 ∧ t.regs 13 = fresh ∧ t.regs 3 = fresh + 24 ∧
      t.regs 12 = answer ok ∧ t.regs 14 = fresh) :=
  dropPayloadAt mapped write leave atItem arg read limit target ex

/-- The final iteration reaches the array release with its exact
allocation size. The verdict stays in R12. -/
theorem dropArray {stop size : Word} (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (leave : Leaving sp fresh stop ok r)
    (done : r 14 + 24 = stop) (nonnull : fresh ≠ 0)
    (limit : readLE m (sp + 2000#64) 8 = fresh + size)
    (target : (base + 0x2cd7f0).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 798, r, f, m, fs⟩ (fun t =>
      DeleteAt base sp fs 836 fresh size m t ∧
      t.regs 5 = sp + 2624 ∧ t.regs 12 = answer ok) := by
  obtain ⟨top, bp, start, last, yes⟩ := leave
  x86_block mapped
  rw [done, last, ite_eq_right (by simp)]
  x86_block mapped
  rw [start, ite_eq_right (by simpa using nonnull)]
  x86_block mapped
  normLeave top bp
  rw [limit, start]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot write (by decide),
    target, _, .refl, ⟨rfl, rfl, rfl, Scan.read_eight .., rfl, ?_, ?_⟩, bp, yes⟩
  · dsimp only
    rw [← BitVec.sub_eq_add_neg, BitVec.add_comm fresh, BitVec.add_sub_cancel]
    rfl
  · exact spill (by decide) (by decide) (fun _ _ _ => rfl)

/-- The loop exits after one element and frees the main vector with
its exact size of 24 bytes. The verdict stays in R12. -/
theorem dropHeader (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (leave : Leaving sp fresh (fresh + 24) ok r)
    (atItem : r 14 = fresh) (nonnull : fresh ≠ 0)
    (limit : readLE m (sp + 2000#64) 8 = fresh + 24)
    (target : (base + 0x2cd7f0).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 798, r, f, m, fs⟩ (fun t =>
      DeleteAt base sp fs 836 fresh 24 m t ∧
      t.regs 5 = sp + 2624 ∧ t.regs 12 = answer ok) :=
  dropArray mapped access write leave (by rw [atItem]) nonnull limit target ex

end BtcLean.Impl.ISA.X86.Verify
