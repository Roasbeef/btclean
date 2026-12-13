import BtcLean.Impl.ISA.RV64.VerifyFrame

/-!
  # VerifyScript through its first library call site

  The caller's 720-byte frame must hold two empty work stacks, the
  saved registers and the canary. The policy-only push check is off.

  Checked claims:
  * From the linked entry the verifier reaches the memset stub with
    the first destination, zero value, 32-byte count and actual link.
  * Reads outside the reserved frames and optional error field are preserved.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base sp guard canary : Word}

/-- The verifier fetches from its loaded symbol, checks the initialized
witness guard and sets up two empty work stacks. The first linked jump
requests a zero fill of the first execution data field. -/
theorem enter (image : Text.Mapped base coreRV64VerifyScript m)
    (fetch : TextAccess p base coreRV64VerifyScript.size)
    (code : DisjointRead sp 720 base coreRV64VerifyScript.size)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 720)
    (cell : DataAccess p.readable (base + 0x6b6b06#64) 8)
    (ptr : readLE m (base + 0x6b6b06#64) 8 = guard)
    (cellSafe : DisjointRead sp 720 (base + 0x6b6b06#64) 8)
    (valid : DataAccess p.readable guard 8)
    (value : readLE m guard 8 = canary)
    (guardSafe : DisjointRead sp 720 guard 8)
    (helper : Text.Mapped (base + 0x20a4c8) coreRV64GuardAcquire m)
    (helperEx : TextAccess p (base + 0x20a4c8) coreRV64GuardAcquire.size)
    (witness : DataAccess p.readable (base + 0x6c32e6) 1)
    (set : readLE m (base + 0x6c32e6) 1 ≠ 0)
    (apart : DisjointRead sp 720 (base + 0x6c32e6) 1)
    (off : r 13 &&& 32 = 0)
    (status : r 15 ≠ 0 → DataAccess p.writable (r 15) 4)
    (separate : r 15 ≠ 0 → DisjointRead (r 15) 4 sp 720) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      Fill base sp guard r 168 217 t ∧ t.regs 18 = selectedWitness base (r 12) ∧
      Saved t.mem sp canary r ∧
      Preserved sp (r 15) m t.mem) := by
  have fits : 0 + 612 ≤ coreRV64VerifyScript.size := by decide +kernel
  have text := region_mapped image 0 612
  have allow := region_span fetch.2 fits
  have safe := region_apart code fits
  rw [BitVec.add_zero] at text allow safe
  have mapped : Text.Mapped base part m := text
  have ex : TextAccess p base part.size := ⟨fetch.1, allow⟩
  have small : DisjointRead sp 600 base part.size :=
    fun i hi => le_trans (by decide : 600 ≤ 720) (safe i hi)
  obtain ⟨⟨pc, regs, heap⟩, path, loc, live, chosen, frame, saved⟩ :=
    initialized mapped safe write aligned stack cell ptr cellSafe valid value guardSafe
      helper helperEx witness set apart ex
  dsimp only at loc live chosen frame saved
  subst pc
  have next := path.mapped mapped ex.2
  obtain ⟨⟨addr, rs, mem⟩, policy, dest, witnessKept, kept, wrote⟩ :=
    policyOff next live off status ex
  dsimp only at dest witnessKept kept wrote
  subst addr mem
  obtain ⟨s, init, fill, same, changes⟩ :=
    firstFill (policy.mapped next ex.2) small write aligned kept ex
  have untouched := (keeps_report heap 1 (lo := 600) separate).trans (keeps_upper changes)
  refine ⟨s, path.trans (policy.trans init), fill,
    same.trans (witnessKept.trans chosen), saved.after untouched, ?_⟩
  intro a n away
  rw [changes _ _ (fun i hi => le_trans (by decide : 600 ≤ 720) (away.1 i hi))]
  by_cases h : r 15 = 0
  · rw [report, ite_eq_left h, frame _ _ away.1]
  · rw [report, ite_eq_right h, (away.2.2 h).read_store, frame _ _ away.1]

end BtcLean.Impl.ISA.RV64.Verify
