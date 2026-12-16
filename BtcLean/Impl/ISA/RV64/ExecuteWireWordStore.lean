import BtcLean.Impl.ISA.RV64.ExecuteWireWordSite

/-!
  # The shared RV64 serializer word transfer

  Checked claims:
  * The four linked stores have the same byte effect as the version transfer.
  * The stack, goroutine, scratch pointer and source capacity remain live.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The low 32-bit source and its three shifted words identify the four bytes. -/
def WireParts (r : Nat → Word) (v : BitVec 32) : Prop :=
  (r 6).truncate 32 = v ∧ r 7 = (v >>> 8).signExtend 64 ∧
  r 8 = (v >>> 16).signExtend 64 ∧ r 9 = (v >>> 24).signExtend 64

private theorem storeLow (m : Memory) (a x : Word) :
    storeLE 1 m a x = storeLE 1 m a ((x.truncate 32).signExtend 64) := by
  funext p
  simp only [storeLE]
  split
  · have zero : (p - a).toNat = 0 := by omega
    rw [zero]
    bv_decide
  rfl

/-- The checked stores write the full low word to offsets zero through
three with exactly the byte order of the earlier version transfer. -/
theorem wireStore {site dst : Word} {v : BitVec 32}
    (mapped : Mapped site wireWordCode m) (ex : TextAccess p site wireWordCode.size)
    (safe : DisjointRead dst 4 site wireWordCode.size)
    (write : Span p.writable dst 4) (aligned : dst.toNat % 8 = 0)
    (addr : r 11 = dst) (parts : WireParts r v) :
    CheckedArrives p ⟨site + 0, r, m⟩ (fun t =>
      t.pc = site + 16 ∧ t.regs = r ∧ t.mem = versionBytes m dst v) := by
  obtain ⟨value, low, mid, high⟩ := parts
  rv_block mapped
  rw [addr, storeLow, value]
  have access := Spend.rvSlot (n := 1) (off := 0#64) write aligned
    (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at access
  have z := safe.storeField 0 1 (by decide)
  rw [BitVec.add_zero] at z
  refine ⟨access, ?_⟩
  have one := mapped.afterStore 1 (v.signExtend 64) z
  rv_block one
  rw [addr, low]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have two := one.afterStore 1 ((v >>> 8).signExtend 64) (safe.storeField 1 1 (by decide))
  rv_block two
  rw [addr, mid]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have three := two.afterStore 1 ((v >>> 16).signExtend 64) (safe.storeField 2 1 (by decide))
  rv_block three
  rw [addr, high]
  exact ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), _, .refl,
    rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
