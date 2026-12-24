import BtcLean.Impl.ISA.RV64.VerifyStackRegion
import BtcLean.Impl.ISA.RV64.VerifyBackupContext
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceOpcode

/-!
  # The locking interpreter on an inherited stack

  The verifier calls EvalScript again with the stack of the unlocking
  script. This module collects what that call needs, for any locking script
  and any legal stack.

  Checked claims:
  * The call satisfies the interpreter's requirements with the saved copy
    protected.
  * The linked jump table is available to every opcode.
  * The inherited stack keeps its array, its payloads and its depth.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Flags)
open SequencePool (headers Earlier)
open Flagged
open StackItems (Items)
open Eval.Payload.Sequence (Context Inherited Table)
open VerifySequenceFixture (live frames range regs kept bounded)
open VerifySequencePool (permissions respond index)
open VerifyWitness (sp low away)
open Verify (child Fields setupLockingScript)

set_option maxRecDepth 65536

variable {s t : State} {sig pk : List UInt8} {flags : Flags}
  {tokens : List Script.Token} {array : Word} {capacity : Nat} {items : Items}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The second interpreter call has its program, library targets and
allocations, and protects the verifier's copy of the stack. -/
theorem AtLock.context (h : AtLock flags sig pk tokens array capacity items t)
    (small : pk.length ≤ 10000) (nonempty : 0 < pk.length) :
    Context permissions lockLive t.mem t.regs 0 0x5300 (child sp) 0x6028 0xc0ffee
      0x10000 (0x10000 + word pk.length) pk := by
  obtain ⟨op, rest, rfl⟩ := List.exists_cons_of_length_pos nonempty
  have zero := resources flags sig small
  have suf := suffix (sig := sig) small []
  have leg := legacyInputs flags sig small
  have keep := h.keep
  obtain ⟨apart, readable, script⟩ := range small
  have now := leg.loaded (loaded small) frames gaps.write keep
  have init := leg.restore gaps.write zero.reserved.image suf.key.2 (environment small) keep
  have lock := locking (sig := sig) small
  have here := lock.protectedReads gaps.write ⟨kept (by decide), away (by decide), lock.object⟩
    ⟨script, apart, lock.script⟩ (kept (by decide +kernel)) suf.cell keep
  have help := zero.protectedReads init gaps.write (kept (by decide +kernel))
    gaps.inverse gaps.maximum keep
  have lib := fun n => (library small n).protectedReads gaps.write gaps.slot keep
  obtain ⟨_, _, minimal, _⟩ := masks flags
  exact (setupLockingScript now frames init minimal here readable script
    (kept (by decide +kernel)) (kept (by decide +kernel)) help
    ((tables small).protectedReads gaps.overflow keep) (fun _ _ => lib _) small h.call).mono
      moreLive

/-- The interpreter's jump table is loaded, and no write of the
interpreter reaches it. -/
theorem AtLock.table (h : AtLock flags sig pk tokens array capacity items t)
    (small : pk.length ≤ 10000) :
    Table permissions lockLive t.mem t.regs (0 + coreRV64EvalScriptBase) (child sp) := by
  obtain ⟨text, safe, _⟩ := dispatch (sig := sig) small
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := h.call
  have fields : Fields sp (registers flags 15) t.regs := ⟨.inr data, status⟩
  have held := safe.mapped h.keep text
  have outside := safe.2.2
  refine ⟨held, safe.1.mono moreLive, away (by decide +kernel),
    ⟨outside.2.1, fields.outside outside⟩, ?_, fun i le => ?_⟩
  · rw [dst]
    exact away (by decide +kernel)
  have all : ∀ j : Fin 108,
      (0 + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + word (4 * j.val)).toNat % 4 = 0 ∧
        (0 + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + word (4 * j.val)).toNat + 4 ≤
          0x1000000 := by decide +kernel
  exact VerifySequenceFixture.access (all ⟨i, by omega⟩)

/-- The locking interpreter owns the items of the unlocking script. -/
theorem AtLock.inherited (h : AtLock flags sig pk tokens array capacity items t)
    (seq : Spend.PushSequence sig tokens) (limit : tokens.length ≤ 1000)
    (small : pk.length ≤ 10000) :
    items.length = tokens.length ∧ Earlier live items ∧ array = headers capacity ∧
      capacity ≤ 2000 ∧ Inherited permissions lockLive t.mem t.regs items array capacity := by
  obtain ⟨s, first, _⟩ := h.path
  obtain ⟨len, early, slot, most, _⟩ := sources first seq limit
  subst slot
  have frame := (resources flags sig small).frame
  have prior := h.stack.inherited h.call (frame.1.mono (resources flags sig small).subset)
  exact ⟨len, early, rfl, most, inherited early (by omega) most prior⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
