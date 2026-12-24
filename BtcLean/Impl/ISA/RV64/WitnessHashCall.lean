import BtcLean.Impl.ISA.RV64.WitnessHashPoint

/-!
  # A service call from RV64 SignatureHash

  The state at a service entry has the return address in RA and the
  receiver or destination in A0.

  Checked claims:
  * The services' scratch area is the lowest part of the stack block.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

/-- The state at a service entry with memory `tmp`. -/
structure Call (k : Service) (sp : Word) (g : Nat → Word) (tmp : Memory) (obj back : Word)
    (u : State) : Prop where
  /-- The linked entry of the service. -/
  pc : u.pc = k.base
  /-- The routine's last stores are done. -/
  mem : u.mem = tmp
  /-- The stack pointer is at the bottom of the frame. -/
  top : u.regs 2 = sp
  /-- RA is the return address. -/
  link : u.regs 1 = here + back
  /-- A0 is the receiver or the destination. -/
  obj : u.regs 10 = obj
  /-- The live pointers in callee-saved registers. -/
  kept : ∀ j ∈ saved, u.regs j = g j

/-- Four KiB under the stack pointer is the lowest part of the block. -/
theorem below_eq (sp : Word) : sp - 4096 = sp + below.1 := by
  rw [BitVec.sub_eq_add_neg]
  exact congrArg (sp + ·) (by decide)

/-- Checking the saved registers one at a time. -/
theorem saved_all {P : Nat → Prop} :
    (∀ j ∈ saved, P j) ↔ P 3 ∧ P 4 ∧ P 8 ∧ P 9 ∧ P 18 ∧ P 19 ∧ P 20 ∧ P 21 ∧ P 22 ∧ P 23 ∧
      P 24 ∧ P 25 ∧ P 26 ∧ P 27 := by
  simp [saved]

/-- The saved registers after a block. Each one was written to its new
value or still has the old one. -/
scoped macro "rv_saved " kept:ident : tactic =>
  `(tactic|
    (refine saved_all.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
        | exact $kept _ (by decide)
        | rfl))

/-- The same after evaluating every register write. It avoids comparing
long chains of writes in the kernel. The list holds `put_apply` and any
named register map in the goal. -/
scoped macro "rv_writes " kept:ident " with " "[" defs:ident,* "]" : tactic =>
  `(tactic|
    (refine saved_all.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) only [$[$defs:term],*, ↓reduceIte] <;>
      first
        | exact $kept _ (by decide)
        | rfl))

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
