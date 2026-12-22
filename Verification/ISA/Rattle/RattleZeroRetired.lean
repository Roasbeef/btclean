import RattleZeroMiddle

/-!
  # Retaining the same sized-delete response in both zero-signature paths

  After the comparison, a matching key reaches CHECKSIG and leaves one
  null item. A mismatch leaves the key between two null items. In each
  case the last call releases the four-slot array. Its actual reply is
  the initial state of the guarded return.

  Checked claims:
  * Forgetting the extra call states yields the original checked NullOutcome.
  * Every such comparison outcome admits a cleanup trace with the array response exposed.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open VerifyWitness (sp)
open Core.StackItems (withItems withRegion)
open Core.SequencePool (headers)

set_option maxRecDepth 65536

/-- The selected comparison, interpreter return and destructor share
the same final array call, concrete service reply and checked RET. -/
def RetiredZero [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash key : List UInt8) (origin target u pre call back out : State) : Prop :=
  let array := headers 4
  ∃ before evaluated main start, NullBooleanTest hash key array target u before ∧
    NullOriginal flags key origin before.mem ∧ NullSource hash before.mem ∧
    Decided (flagRegisters flags) live evaluated.mem sp 0x6000 0x5000
      (if Hash160.hash160 key = hash then 2 else 11) false out ∧
    ToMainNull flags.p2sh key evaluated main ∧ main.pc = coreAMD64VerifyScriptBase + 750 ∧
    CheckedTrace permissions start pre ∧ pre.mem = start.mem ∧
    ArrayCall false array pre call back ∧ RetireRun flags false back out ∧
    if Hash160.hash160 key = hash then
      start = main ∧ ∃ checked handler entry t done last,
        NullMatched flags key array origin target before checked ∧
        NullSigInvocation flags hash key origin checked handler entry ∧
        NullBuiltPush flags hash key array origin entry t done last ∧
        ∃ s exhausted epilogue result returned,
          NullFindReturn hash last s exhausted epilogue result ∧
          NullHelperReturn handler entry result returned ∧
          NullPost flags hash key origin returned ∧
          NullFalseResult flags hash key origin returned evaluated
    else
      NullRejected flags key array origin before evaluated ∧
        ViaDelete permissions (withItems (withRegion live array 96) []) respond
          coreAMD64VerifyScriptBase sp 798 keySlot (Tokenizer.word key.length) main start

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin target u pre call back out : State} [supplied : Core.CallerMemory (BitVec 64)]

/-- Both cleanup paths give the checked comparison outcome and use
the very same array reply in the checked and processor executions. -/
theorem RetiredZero.checked
    (h : RetiredZero flags hash key origin target u pre call back out) :
    NullOutcome flags hash key origin target u out ∧
      ArrayCall false (headers 4) pre call back ∧ RetireRun flags false back out := by
  obtain ⟨before, evaluated, main, start, test, original, source, verdict, path, pc,
    trace, mem, issued, retire, branch⟩ := h
  have array : Released false (headers 4) [] start back := by
    rw [Released]
    exact ⟨pre, call, trace, mem, issued⟩
  refine ⟨⟨before, evaluated, test, original, source, verdict, ?_⟩, issued, retire⟩
  by_cases same : Hash160.hash160 key = hash
  · rw [ite_eq_left same] at branch ⊢
    obtain ⟨rfl, checked, handler, entry, t, done, last, pass, inv, built, s, exhausted,
      epilogue, result, returned, scan, helper, post, eval⟩ := branch
    exact ⟨checked, handler, entry, t, done, last, pass, inv, built, s, exhausted, epilogue,
      result, returned, scan, helper, post, eval, _, back, path, pc, array.checked, retire.2.1⟩
  rw [ite_eq_right same] at branch ⊢
  have releases : Released false (headers 4) [(keySlot, key)] main back := by
    rw [Released]
    exact ⟨start, branch.2, array⟩
  exact ⟨branch.1, main, back, path, pc, releases.checked, retire.2.1⟩

/-- The same comparison, selected branch and interpreter result yield
a terminal execution that keeps the array call and its exact reply. -/
theorem retire_zero (h : NullOutcome flags hash key origin target u out)
    (size : hash.length = 20) :
    ∃ pre call back final, RetiredZero flags hash key origin target u pre call back final := by
  obtain ⟨before, evaluated, test, original, source, _, branch⟩ := h
  by_cases same : Hash160.hash160 key = hash
  · rw [ite_eq_left same] at branch
    obtain ⟨checked, handler, entry, t, done, last, pass, inv, built, s, exhausted,
      epilogue, result, returned, scan, helper, post, eval, _⟩ := branch
    obtain ⟨main, path, site, frame, route⟩ := eval.toMain size
    change Routed evaluated.mem main.mem sp (registers 9) 2 at route
    have cap : readLE main.mem (sp + 2000#64) 8 = headers 4 + 96#64 := by
      have limit := eval.head.2.2
      rw [BitVec.add_assoc] at limit
      obtain ⟨_, _, unchanged, spill⟩ := route
      have gap : DisjointRead sp 1968 (sp + 2000#64) 8 :=
        separate (by decide) (by decide) (by decide)
      rw [spill _ _ gap, report_read statusSlot _ _ _ _ (by decide), unchanged]
      exact limit
    have empty : readLE main.mem (headers 4) 8 = 0 := by
      have kept (a : Word) (k : Nat) (span : Span live a k) :
          DisjointRead a k (headers 4) 8 := by
        simpa using (eval.slots.apart span).flip.field 0 8 (by decide)
      have gap : Verify.Outside sp (registers 9) (headers 4) 8 :=
        ⟨kept _ _ (held (by decide)), fun _ => kept _ _ (held (by decide))⟩
      exact (route.preserved _ _ gap).trans eval.item.1
    obtain ⟨back, final, ⟨releases, run⟩, decided⟩ :=
      (last_empty frame site empty cap eval.slots).decision (s := evaluated) route
    rw [Released] at releases
    obtain ⟨pre, call, trace, mem, issued⟩ := releases
    refine ⟨pre, call, back, final, before, evaluated, main, main,
      test, original, source, ?_⟩
    rw [ite_eq_left same, ite_eq_left same]
    exact ⟨decided, path, site, trace, mem, issued, run, rfl, checked, handler, entry, t,
      done, last, pass, inv, built, s, exhausted, epilogue, result, returned,
      scan, helper, post, eval⟩
  rw [ite_eq_right same] at branch
  obtain ⟨main, path, site, frame, route⟩ := branch.1.toMain source size
  have limit := branch.1.header.2.2
  rw [BitVec.add_assoc] at limit
  obtain ⟨cap, data, null⟩ := route.beforeMiddleNull (array := headers 4) (capacity := 4)
    statusSlot (fun _ => held (a := registers 9) (by decide)) (held (by decide)) limit
    branch.1.pair (by decide) branch.1.empty
  obtain ⟨back, final, ⟨releases, run⟩, decided⟩ :=
    (last_middle_key frame site cap data null).decision (s := evaluated) route
  rw [Released] at releases
  obtain ⟨start, drop, array⟩ := releases
  rw [Released] at array
  obtain ⟨pre, call, trace, mem, issued⟩ := array
  refine ⟨pre, call, back, final, before, evaluated, main, start, test, original, source, ?_⟩
  rw [ite_eq_right same, ite_eq_right same]
  exact ⟨decided, path, site, trace, mem, issued, run, branch.1, drop⟩

#assert_axioms RetiredZero
#assert_axioms RetiredZero.checked
#assert_axioms retire_zero

end BtcLean.Impl.ISA.X86.Rattle
