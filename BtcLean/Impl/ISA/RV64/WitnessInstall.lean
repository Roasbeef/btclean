import BtcLean.Impl.ISA.RV64.WitnessPrepare
import BtcLean.Impl.ISA.Core.Install
import BtcLean.Impl.ISA.Frame

/-!
  # Publishing a witness program into an empty vector

  The verifier initializes all three pointers to zero before calling
  the helper. The null start pointer bypasses sized delete.

  Checked claims:
  * All three fields receive the pointers for the fresh allocation.
  * The helper reaches the guard test with a true result.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

/-- With an unallocated destination, the three stores install the
new program vector and the linked branch avoids sized delete. -/
theorem install {dst : Word} {n : Nat}
    (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size)
    (safe : DisjointRead (r 12) 24 base coreRV64IsWitnessProgram.size)
    (read : Span p.readable (r 12) 24) (write : Span p.writable (r 12) 24)
    (aligned : (r 12).toNat % 8 = 0)
    (empty : readLE m (r 12) 8 = 0)
    (ready : Ready r regs sp guard dst n) :
    CheckedArrives p ⟨base + 280, regs, m⟩ (fun t =>
      t.pc = base + 104 ∧ t.mem = Output.install m (r 12) dst n ∧
      Live r t.regs sp guard ∧ t.regs 10 = 1) := by
  obtain ⟨live, vec, ptr, last, cap⟩ := ready
  have one := mapped.afterStore (a := r 12) 8 dst (Output.narrow safe (by decide))
  have two := mapped_store (off := 8) (n := 8) (v := dst + word n) safe (by decide) one
  have three := mapped_store (off := 16) (n := 8) (v := dst + word n) safe (by decide) two
  have get : DataAccess p.readable (r 12) 8 :=
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩
  have start : DataAccess p.writable (r 12) 8 :=
    ⟨aligned, by simpa using write.field 0 8 (by decide)⟩
  rv_block mapped
  rw [vec, ptr, empty]
  refine ⟨get, Spend.rvSlot read aligned (by decide) (by decide) (by decide), start, ?_⟩
  rv_block one
  rw [vec, last]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block two
  rw [vec, cap]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block three
  rv_block three
  refine ⟨_, .refl, rfl, rfl, ?_, rfl⟩
  simp (config := { decide := true }) only [Live, put_apply, ↓reduceIte]
  exact live

end BtcLean.Impl.ISA.RV64.Verify.Witness
