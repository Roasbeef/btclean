import BtcLean.Impl.ISA.X86.HeapCall

/-!
  # Calls at a fixed distance from a stack address on x86-64

  Checked claims:
  * If the last store of a routine is a return link and the stack pointer
    addresses it, then the routine has made a call.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)

variable {heap : Memory} {fs q pc back o link : Word} {t : State}

/-- A call from a routine whose stack pointer is `q + o`. The live values are
those that the registers hold at the entry. -/
theorem Calling.at_slot (place : o + 18446744073709551608#64 = link) (pc_ : t.pc = pc)
    (tls : t.fsBase = fs) (mem : t.mem = storeLE 8 heap (q + link) back)
    (top : t.regs 4 = q + link) : Calling (q + o) fs t.regs heap pc back t := by
  have eq : q + o - 8 = q + link := by
    rw [linkSlot_eq, BitVec.add_assoc, place]
  exact ⟨pc_, tls, eq ▸ mem, eq ▸ top, fun _ _ => rfl⟩

/-- A call from a routine whose stack pointer is `q`. -/
theorem Calling.at_top (pc_ : t.pc = pc) (tls : t.fsBase = fs)
    (mem : t.mem = storeLE 8 heap (q + 18446744073709551608#64) back)
    (top : t.regs 4 = q + 18446744073709551608#64) : Calling q fs t.regs heap pc back t :=
  ⟨pc_, tls, linkSlot_eq q ▸ mem, linkSlot_eq q ▸ top, fun _ _ => rfl⟩

end BtcLean.Impl.ISA.X86
