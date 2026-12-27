import BtcLean.Impl.ISA.RV64.Reflect.Stretch

/-!
  # The return of a checked function

  The return address is a free base address, so the last instruction of a
  function is not part of a checked stretch.

  Checked claims:

  * the return instruction continues at the return address with the same
    registers and memory
-/

namespace BtcLean.Impl.ISA.RV64.Reflect

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.Reflect

variable {G : Setting} {A : Assignment} {p : Permissions} {lib : Library} {s : Snapshot}
  {u : State} {pc width b : Nat}

/-- The return instruction continues at the return address. -/
theorem Setting.back (fits : G.Fits A p lib u) (held : s.Holds G.table A G.shapes u)
    (at_ : s.pc = pc) (dec : G.code.fetch pc = some (.jalr 0 1 0, width)) (even : pc % 2 = 0)
    (link : s.reg 1 = .addr b 0) (back : (A.base b).toNat % 2 = 0) :
    Served p lib (fun v => v = ⟨A.base b, u.regs, u.mem⟩) u := by
  subst at_
  obtain ⟨fetched, low, high⟩ := CodeNumeral.fetch_holds fits.loaded.mapped dec u.regs
  rw [← held.pc] at fetched
  have size : G.code.bytes.size = G.code.size := by simp [CodeNumeral.bytes]
  have span := fits.loaded.executable
  rw [size] at span
  have part := span.field (s.pc - G.code.base) width (by omega)
  rw [← BitVec.ofNat_add, show G.code.base + (s.pc - G.code.base) = s.pc by omega,
    ← held.pc] at part
  have align : u.pc.toNat % 2 = 0 := by
    rw [held.pc, BitVec.toNat_ofNat]
    omega
  have ra : u.regs 1 = A.base b := by
    have := held.regs 1
    rw [link] at this
    exact this.trans (BitVec.add_zero _)
  have clear : (A.base b + 0) &&& ~~~1 = A.base b := by
    have bit : (A.base b).toNat % 2 = 0 := back
    generalize A.base b = x at bit ⊢
    have : x &&& 1 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      simpa using bit
    bv_decide
  have moved : Btcd.RiscV.execute (.jalr 0 1 0) width u = ⟨A.base b, u.regs, u.mem⟩ := by
    change State.mk ((u.regs 1 + 0) &&& ~~~1) u.regs u.mem = _
    rw [ra, clear]
  exact .code (.single ⟨align, .jalr 0 1 0, width, fetched, part, trivial, moved⟩) (.done rfl)

end BtcLean.Impl.ISA.RV64.Reflect
