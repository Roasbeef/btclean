import SailExecuteKeyOperandClear

/-!
  # The paired legacy verifier call

  Recover the key after the two object clears. The handler
  passes the key first, the signature second and the original
  engine after both slices.

  Checked claims:
  * The measured verifier entry and the +1728 link belong to the
    same popped pair.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram below)
open Spend (PushSequence)
open Execute (callBaseVerifier)
open EngineWitness.KeyHash (CheckSigCall CheckSigPopped BaseVerifier)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {z a s : State}

/-- The actual legacy selection and both object clears reach
the paired verifier constructor with both measured slices. -/
theorem invokeBase (pops : CheckSigPopped sig signature key a s)
    (call : CheckSigCall m i sig h signature key z a)
    (loaded : Loaded ram OperandImages s.mem)
    (unlock : PushSequence sig [signature, key]) :
    ∃ t, BaseVerifier sig signature key a t ∧
      Relation.ReflTransGen (PairedIn ram OperandImages) s t := by
  obtain ⟨u, ready, chosen⟩ := selectBase pops call loaded unlock
  obtain ⟨perm, image, _⟩ := loaded _ _ .handler
  have ex : TextAccess operandPolicy btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size :=
    member_access .handler perm
  obtain ⟨v, init, cleared⟩ :=
    prepareBase ready (pops.legacy call).1 (chosen.mapped image ex.2) ex
  obtain ⟨_, _, top, g, engine, data, len, space, _⟩ := id ready
  obtain ⟨rs, rg, vm, d, l, c⟩ := init.2.2.1
  have steps : CheckedTrace operandPolicy s v := chosen.trans cleared
  obtain ⟨t, path, pc, ra, stack, thread, arg, x, y, z, sigData, sigLen, sigCap, mem⟩ :=
    callBaseVerifier (r := v.regs) (steps.mapped image ex.2) ex
      (rs.trans top) (below (by decide)) (by decide)
  rw [← init.2.1] at path
  obtain ⟨ptr, size, cap⟩ := init.keyWords ready pops
  obtain ⟨_, _, _, _, base, n, k, _⟩ := pops.result
  have route : CheckedTrace operandPolicy s t := (chosen.trans cleared).trans path
  have paired := (operandStep loaded route (by rw [pc]; decide)).2
  exact ⟨t, ⟨⟨s, u, v, pops, ready, init, path.mono operandAllowed, mem⟩, pc, ra,
    ⟨stack, thread.trans (rg.trans g)⟩, arg.trans (vm.trans engine),
    ⟨x.trans ptr, y.trans size, z.trans cap⟩,
    sigData.trans (d.trans (data.trans base)), sigLen.trans (l.trans (len.trans n)),
    sigCap.trans (c.trans (space.trans k))⟩, paired⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.invokeBase

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
