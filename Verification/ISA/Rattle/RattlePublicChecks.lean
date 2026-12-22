import RattlePublicSelected

/-!
  # Checks on the physical error and public return

  Project a witness from both finite processor runs. The initial
  request, parser return and public object have the same field values.
  Separately, use one-byte changes to exercise the classifier branches.

  Checked claims:
  * Every admitted caller and service response yields a public result.
  * Changing the sequence tag or either sign bit selects distinct faults.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open _root_.X86.Decode (Dialect)
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Script (Token)
open BtcLean.Impl.ISA.Spend (DerFailure)
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

/-- Both finite processor runs yield witnesses. The object passed to
the conversion, the returned heap copy and the public error agree on
the code, message pointer and length, and the public nil test rejects. -/
theorem PublicEncoding.result {i : Nat} {signature key : Token} {method : UInt8}
    {m : Memory} {flags : BtcLean.Script.Flags} {a t u : State} {fault : DerFailure}
    {d : Dialect} {bias : Nat} {verdict : Bool}
    (run : PublicEncoding m flags i signature key method a t u fault verdict)
    (dial : Tested d) (page : bias % pageBytes = 0) (f : _root_.X86.Flags)
    (box allocation assignment : Memory) :
    ∃ z c ram q back y out r final,
      Realizes false bias (entryRegs u f) c ram q ∧ ObservedBox fault bias ram q ∧
      DerReturned fault box u z c back y ∧
      Realizes false bias (entryRegs u f) y out r ∧ ObservedError u fault bias out r ∧
      DerPropagation m fault signature a t y allocation assignment final ∧
      DerObserved m fault final verdict ∧ SameError bias out r final ∧
      ramWord bias ram (q.gpr.get .rbx) = readLE final.mem (final.regs 3) 8 ∧
      ramWord bias ram (q.gpr.get .rbx + 8) = readLE final.mem (final.regs 3 + 8) 8 ∧
      ramWord bias ram (q.gpr.get .rbx + 16) = readLE final.mem (final.regs 3 + 16) 8 ∧
      (final.regs 0 == 0) = verdict ∧ verdict = false := by
  obtain ⟨_, _, _, c, _, _, request⟩ := run
  obtain ⟨ram, q, first, z, _, _, observed, response⟩ := (request dial page f).result
  obtain ⟨back, y, ret, linked⟩ := response box
  obtain ⟨final, path, caller, epilogue⟩ := linked allocation assignment
  obtain ⟨out, r, last, physical, same⟩ := (epilogue f).result
  obtain ⟨code, ptr, len⟩ := observed.2.2.2.2.2
  obtain ⟨number, addr, size⟩ := caller.fields
  exact ⟨z, c, ram, q, back, y, out, r, final, first, observed, ret, last, physical, path,
    caller, same, code.trans number.symm, ptr.trans addr.symm, len.trans size.symm,
    caller.rejected, caller.rejected.symm.trans path.observed.rejected⟩

/-- The shortest strict pair passes. Three body mutations select
distinct faults, and changing just the hash type preserves the last one. -/
theorem classified_field_changes :
    DerFailure.classify [48, 6, 2, 1, 1, 2, 1, 1, 1] = none ∧
    DerFailure.classify [49, 6, 2, 1, 1, 2, 1, 1, 1] = some .sequenceTag ∧
    DerFailure.classify [48, 6, 2, 1, 129, 2, 1, 1, 1] = some .negativeR ∧
    DerFailure.classify [48, 6, 2, 1, 1, 2, 1, 129, 1] = some .negativeS ∧
    DerFailure.classify [48, 6, 2, 1, 1, 2, 1, 129, 2] = some .negativeS := by
  decide +kernel

#assert_axioms PublicEncoding.result
#assert_axioms classified_field_changes

end BtcLean.Impl.ISA.X86.Rattle
