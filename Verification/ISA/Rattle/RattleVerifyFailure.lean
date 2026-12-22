import RattleVerifyDecision
import BtcLean.Impl.ISA.X86.VerifySavedPairDerWeight

/-!
  # The two interpreter failures feed the same Core epilogue

  The hash check and the strict encoding check leave different
  stack depths. Recover the terminal state from the measured
  stack of each path.

  Checked claims:
  * A hash mismatch returns status eleven after skipping the null item.
  * A strict encoding failure returns status 23 after both payload releases.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open VerifyWitness (sp)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array ptr address code : Word}
  {s t u back out origin target : State} {hash signature key : List UInt8}

/-- A failed locking invocation releases any saved copy and both
main payloads. The final response feeds the exact processor run. -/
def FailureEnd (flags : Script.Flags) (signature key : List UInt8)
    (array ptr address : Word) (s back out : State) (code : Word) : Prop :=
  ∃ main, ToMain flags.p2sh signature key s main ∧ main.pc = coreAMD64VerifyScriptBase + 750 ∧
    DeletedReturn flags false array [(ptr, signature), (address, key)] main back out ∧
    Decided (flagRegisters flags) live s.mem sp 0x6000 0x5000 code false out

/-- The processor exit gives the original checked failure with its
exact intermediate delete response and status. -/
theorem FailureEnd.checked
    (h : FailureEnd flags signature key array ptr address s back out code) :
    FailureReturn flags signature key array ptr address s out ∧
    Decided (flagRegisters flags) live s.mem sp 0x6000 0x5000 code false out ∧
    RetireRun flags false back out := by
  obtain ⟨main, path, site, ⟨deleted, run⟩, verdict⟩ := h
  exact ⟨⟨main, back, path, site, deleted.checked, run.2.1⟩, verdict, run⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A mismatching key hash leaves the original operands and a final
null item in the live array. The caller reports status eleven. -/
theorem mismatch_exit
    (h : Verify.SequencePool.KeyHash.Backup.Rejected flags signature key array ptr address s t u)
    (source : Source hash t.mem) (size : hash.length = 20) :
    ∃ back out, FailureEnd flags signature key array ptr address u back out 11 := by
  obtain ⟨main, path, site, frame, route⟩ := h.toMain source size
  have limit := h.header.2.2
  rw [BitVec.add_assoc] at limit
  obtain ⟨cap, data, null⟩ := route.beforeNull (array := array) (capacity := 4) statusSlot
    (fun _ => held (a := registers 9) (by decide)) (held (by decide)) limit h.pair
    (by decide) h.empty
  obtain ⟨back, out, released, decided⟩ :=
    (last_pair_empty (flags := flags) ⟨frame.env, frame.tls, frame.bounds⟩ site cap data
      null).decision (s := u) route
  exact ⟨back, out, main, path, site, released, decided⟩

/-- A DERSIG failure leaves both input vectors and their owned
bytes. Their two deletes precede the return with status 23. -/
theorem encoding_exit
    (h : EncodingRoute flags hash signature key ptr address origin target u t)
    (size : hash.length = 20)
    (bad : flags.derSig = true ∧ Der.isStrict signature.dropLast = false) :
    ∃ back out, FailureEnd flags signature key (Core.SequencePool.headers 4)
      ptr address t back out 23 := by
  obtain ⟨_, _, src, path⟩ := h
  rw [ite_eq_left (by simp [bad.1, bad.2])] at path
  obtain ⟨_, _, _, exit, caller⟩ := path
  obtain ⟨_, link, tls, restore, no, _, written, stack⟩ := exit
  obtain ⟨main, path, site, frame, route⟩ :=
    caller.failedToMain src size link tls restore no stack.header written
  obtain ⟨cap, data⟩ := stack.routed route statusSlot (held (by decide)) fun _ =>
    held (a := registers 9) (by decide)
  have owned : Eval.Payload.Appended permissions live main.mem (Core.SequencePool.headers 4) 4
      [(ptr, signature), (address, key)] := ⟨data, stack.storage.2⟩
  obtain ⟨back, out, released, decided⟩ :=
    (last_items frame site cap stack.nonempty stack.fits owned).decision (s := t) route
  exact ⟨back, out, main, path, site, released, decided⟩

#assert_axioms FailureEnd
#assert_axioms FailureEnd.checked
#assert_axioms mismatch_exit
#assert_axioms encoding_exit

end BtcLean.Impl.ISA.X86.Rattle
