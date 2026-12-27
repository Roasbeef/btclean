import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
  # The registers of `AcceptBlockHeader` in Core on RV64

  Checked claims:
  * `from_there`: a run goes on from an intermediate point.
  * `status_flags`: the sign of a loaded status does not change its lower flags.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open Wide

/-- The registers `u` while the function works with the header. The registers were `r` at the
start. -/
structure Regs (cell c : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 544#64
  /-- The `ChainstateManager`. -/
  u8 : u 8 = c
  /-- The state. -/
  u9 : u 9 = r 12
  /-- The block hash. -/
  u18 : u 18 = r 2 - 216#64
  /-- The place for the entry. -/
  u21 : u 21 = r 13
  /-- The proof of work of the whole chain was checked. -/
  u22 : u 22 = r 14
  /-- The header. -/
  u23 : u 23 = r 11
  /-- The address of the guard. -/
  u24 : u 24 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

/-- Go on from an intermediate point. -/
theorem from_there {p : Permissions} {lib : Library} {s : State} {pc : Word}
    {hold : (Nat → Word) → Memory → Prop} {post : State → Prop}
    (h : Leads p lib s (Reached pc hold))
    (next : ∀ v out, hold v out → Leads p lib ⟨pc, v, out⟩ post) : Leads p lib s post := by
  refine h.bind ?_
  rintro ⟨_, v, out⟩ ⟨rfl, done⟩
  exact next v out done

/-- The load of a status extends its sign. The lower flags stay the same. -/
theorem status_flags (v : Word) {f : Nat} (small : f < 2 ^ 32) :
    BitVec.signExtend 64 (v.setWidth 32) &&& BitVec.ofNat 64 f = v &&& BitVec.ofNat 64 f := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth]
  by_cases lt : i < 32
  · simp [lt, BitVec.getLsbD_eq_getElem hi]
  · have none : f.testBit i = false :=
      Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have whole : f % 18446744073709551616 = f :=
      Nat.mod_eq_of_lt (small.trans (by decide : 2 ^ 32 < 18446744073709551616))
    simp [BitVec.getElem_eq_testBit_toNat, whole, none]

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
