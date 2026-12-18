import SailExecuteKeyOperandSignature

/-!
  # The paired route from the signature pop to the legacy verifier

  The supplied signature is nonempty. The retained engine has
  zero flags, no witness program and no Taproot state.

  Checked claims:
  * Saving the actual signature and checking the engine reaches
    the first legacy object clear.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open PushFixture (ram below)
open Spend (PushSequence)
open EngineWitness (separate writable)
open BtcLean.Impl.ISA.Scan (Framed)
open EngineWitness.KeyHash (CheckSigCall CheckSigPopped checkSigSP LegacyReady)
open Execute (saveSignature signatureSaved_framed selectLegacy)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {z a s : State}

/-- The original legacy selection conditions hold on the paired
path after both pops. -/
theorem selectBase (pops : CheckSigPopped sig signature key a s)
    (call : CheckSigCall m i sig h signature key z a)
    (loaded : Loaded ram OperandImages s.mem)
    (unlock : PushSequence sig [signature, key]) :
    ∃ t, LegacyReady s t ∧ CheckedTrace operandPolicy s t := by
  obtain ⟨pc, top, g, _, _, len, _, nil, _⟩ := pops.result
  obtain ⟨ex, image, _⟩ := loaded _ _ .handler
  obtain ⟨u, run, next, sp, thread, engine, data, size, cap, heap⟩ :=
    saveSignature (r := s.regs) (sp := checkSigSP) (vm := EngineWitness.window 0)
      (p := operandPolicy) image (member_access .handler ex)
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide)
      top nil ⟨by decide, below (by decide)⟩ pops.saved.2.2.2.1
  rw [← pc] at run
  have keep : Framed s.mem u.mem (checkSigSP + 360) 64 :=
    heap ▸ signatureSaved_framed _ _ _ _ _
  obtain ⟨program, flags, taproot⟩ := pops.legacy call
  have nz : u.regs 11 ≠ 0 := by
    obtain ⟨pos, bound⟩ := unlock.bounds signature (by simp)
    rw [size, len]
    intro zero
    have eq := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat] at eq
    change _ = 0 at eq
    omega
  obtain ⟨t, choose, after, st, tg, vm, ptr, n, space, more⟩ :=
    selectLegacy (r := u.regs) (p := operandPolicy) (run.mapped image (member_access .handler ex).2)
      (member_access .handler ex) engine (heapRead (by decide) (by decide)) (by decide)
      ((keep _ _ (separate (by decide) (by decide) (by decide))).trans program)
      ((keep _ _ (separate (by decide) (by decide) (by decide))).trans flags)
      ((keep _ _ (separate (by decide) (by decide) (by decide))).trans taproot) nz
  rw [← next] at choose
  rw [sp, heap] at more
  have route : CheckedTrace operandPolicy s t := run.trans choose
  exact ⟨t, ⟨route.mono operandAllowed, after, st.trans sp, tg.trans (thread.trans g), vm,
    ptr.trans data, n.trans size, space.trans cap, more⟩, route⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.selectBase

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
