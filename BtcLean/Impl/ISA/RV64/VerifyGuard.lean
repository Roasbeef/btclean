import BtcLean.Impl.ISA.RV64.VerifyEntry

/-!
  # The initialized witness object in VerifyScript

  The interpreter and its caller share the same C++ guard helper.
  The caller can receive a witness pointer or supply its own static
  empty witness when that argument is null.

  Checked claims:
  * The loaded guard has the address pinned for the empty witness.
  * Both pointer choices reach the error slot test with the live
    interpreter arguments and caller saves intact.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard canary : Word}

/-- The guard helper and guard object share VerifyScript's relocation bias. -/
theorem locations (bias : Word) :
    let pc := bias + coreRV64VerifyScriptBase
    pc + 0x20a4c8 = bias + coreRV64GuardAcquireBase ∧
    pc + 0x6c32e6 = bias + coreRV64WitnessGuard ∧
    pc + 0x6c32ce = bias + coreRV64EmptyWitness := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

/-- A null pointer selects the verifier's initialized empty witness. -/
def selectedWitness (base provided : Word) : Word :=
  if provided = 0 then base + 0x6c32ce else provided

private theorem selectWitness (mapped : Text.Mapped base part m)
    (zero : regs 10 = 0) (live : Live r sp guard regs)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 102, regs, m⟩ (fun t =>
      t.pc = base + 110 ∧ Live r sp guard t.regs ∧ t.mem = m ∧
      t.regs 18 = if regs 18 = 0 then base + 0x6c32ce else regs 18) := by
  rv_block mapped
  rw [zero, ite_eq_right (by decide)]
  rv_block mapped
  by_cases h : regs 18 = 0
  · rw [ite_eq_left (by simpa using h)]
    rv_block mapped
    refine ⟨_, .refl, rfl, ?_, rfl, ?_⟩
    · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
    · rw [ite_eq_left h]
      rfl
  · rw [ite_eq_right (by simpa using h)]
    exact ⟨_, .refl, rfl, live, rfl, (ite_eq_right h).symm⟩

/-- A nonzero witness guard selects the initialized path. Null and non-null
witness arguments both reach the error pointer test. -/
theorem initialized (mapped : Text.Mapped base part m)
    (safe : DisjointRead sp 720 base part.size)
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
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + 110 ∧ Live r sp guard t.regs ∧
      t.regs 18 = selectedWitness base (r 12) ∧
      Framed m t.mem sp 720 ∧ Saved t.mem sp canary r) := by
  obtain ⟨s, path, pc, saved, arg, raw, live, frame, keep⟩ :=
    start mapped safe write aligned stack cell ptr cellSafe valid value guardSafe ex
  have image := path.mapped helper helperEx.2
  rw [Guard.aligned_add ex.1 (by decide)] at pc
  have entry : (⟨base + 0x20a4c8, s.regs, s.mem⟩ : State) = s := by rw [← pc]
  have done := Guard.returns_initialized (r := s.regs) image helperEx
    (arg.symm ▸ witness) (by rw [arg, frame _ _ apart]; exact set)
    (by rw [saved]; exact Guard.aligned_add ex.1 (by decide))
  rw [entry] at done
  obtain ⟨before, ⟨addr, regs, heap⟩, through, _, ret, dest, zero, same, held⟩ := done
  dsimp only at dest zero same held
  rw [saved] at dest
  subst addr heap
  have kept : Live r sp guard regs := by
    simpa (disch := decide) only [Live, held] using live
  obtain ⟨t, tail, ready, intact, mem, choice⟩ :=
    selectWitness (frame.mapped safe mapped) zero kept ex
  have input : regs 18 = r 12 := (held 18 (by decide) (by decide)).trans raw
  rw [input] at choice
  refine ⟨t, path.trans ((through.tail ret).trans tail), ready, intact, choice, ?_⟩
  rw [mem]
  exact ⟨frame, keep⟩

end BtcLean.Impl.ISA.RV64.Verify
