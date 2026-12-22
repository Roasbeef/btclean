import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupBooleanRelease

/-!
  # The mismatching hash returns to the flagged verifier

  The branch stores status 11 at the caller's error address.
  The reader delete touches only its link, so the guard and
  the six saved registers still identify the locking call.

  Checked claims:
  * A mismatch returns zero at VerifyScript +523 with error 11.
  * The active pair, null third pointer and optional P2SH copy survive.
  * The checker, witness pointer and flag word still belong to the same caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open Core.StackItems (Items prior)

variable {flags : Script.Flags} {hash signature key : List UInt8} {address array a : Word}
  {result entry next back : State} {items : Items}

/-- An equality failure returns with three occupied slots. The
last pointer is null, so only the first two payloads need deletion. -/
theorem BooleanTest.emptyTop
    (h : BooleanTest hash signature key array ptr address v u t)
    (wrong : Hash160.hash160 key ≠ hash) :
    Core.Output.Header (failedMemory t.mem) (sp + 1984#64) array (array + 72) (array + 96) ∧
      readLE (failedMemory t.mem) (array + 48) 8 = 0 := by
  have main : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have err : DisjointRead (registers 9) 4 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have high {a n} (area : Span live a n) : DisjointRead a n (array + 48) 8 :=
    (h.pair.2.2.apart (prior _ area)).flip.field 48 8 (by decide)
  refine ⟨h.header.after fun i hi =>
    failedRead _ (main.field i 8 hi) (err.field i 8 hi), ?_⟩
  rw [failedRead _ (high (held (by decide))) (high (held (by decide)))]
  have item := h.item.1.1
  simpa [booleanPtr, wrong] using item

/-- The mismatch path binds the reader release, checked RET, original
locking call and actual EQUALVERIFY status to the same states. -/
structure Rejected (flags : Script.Flags) (signature key : List UInt8)
    (array ptr address : Word) (s t endAt : State) : Prop where
  /-- The failed comparison first releases the reader and then returns. -/
  via : ∃ back, Eval.Payload.ViaDelete permissions
    (Eval.Payload.Sequence.occupied live array 4 [(ptr, signature), (address, key)]) respond
    coreAMD64EvalScriptBase sp (reader 20) 20 t back ∧ Returns permissions back (· = endAt)
  /-- Execution resumes in the original VerifyScript caller. -/
  pc : endAt.pc = coreAMD64VerifyScriptBase + 523
  /-- The interpreter retained the original thread segment. -/
  tls : endAt.fsBase = 0x6000
  /-- The saved registers match the actual locking invocation. -/
  restored : GetOp.Restored s.regs endAt.regs
  /-- The interpreter returned false. -/
  result : endAt.regs 0 = 0
  /-- Only the error word and the reader return link were stored. -/
  mem : endAt.mem = failedMemory t.mem
  /-- The verifier sees the exact EQUALVERIFY error. -/
  status : readLE endAt.mem (registers 9) 4 = 11
  /-- The active array still contains the two original payloads. -/
  pair : Eval.Payload.Appended permissions live endAt.mem array 4 [(ptr, signature), (address, key)]
  /-- The third occupied slot holds the empty result. -/
  header : Core.Output.Header endAt.mem (sp + 1984#64) array (array + 72) (array + 96)
  /-- The null third pointer needs no payload release. -/
  empty : readLE endAt.mem (array + 48) 8 = 0
  /-- The same caller retains its flags, checker, witness pointer and conditional copy. -/
  caller : Original flags signature key s endAt.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The mismatching key returns to VerifyScript with the
EQUALVERIFY error, via the reader cleanup and checked RET. -/
theorem BooleanTest.fail
    (h : BooleanTest hash signature key array ptr address v u t)
    (handler : EqualAt hash array items next entry v) (size : hash.length = 20)
    (caller : Original flags signature key s t.mem)
    (wrong : Hash160.hash160 key ≠ hash) :
    ∃ endAt, Rejected flags signature key array ptr address s t endAt := by
  obtain ⟨back, via, pc, tls, bp, no, mem⟩ := h.release handler size wrong
  obtain ⟨_, image, _⟩ := handler.loaded size h.reads
  have kept : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript back.mem := by
    rw [mem]
    exact externalCode (fun _ _ safe => failedRead _ (safe.2.storeField 4096 8 (by decide))
      (safe.1.2.2.2 (by decide))) image
      (executable (by decide) (by decide +kernel)) (held (by decide +kernel))
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have code := region_mapped kept 0 2048
  have run := region_span ex (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code run
  have saved : Original flags signature key s (failedMemory t.mem) :=
    caller.after fun _ _ gap =>
      failedRead _ (gap.2.1.storeField 4096 8 (by decide)) gap.2.2.2.2.2
  obtain ⟨start, retained, _⟩ := saved.caller
  rw [← mem] at retained
  have ret := Eval.retireAfter (f := back.flags) (regs := back.regs) false code
    (readable (by decide)) start.2.2.1 retained bp no run
  rw [← pc, ← tls] at ret
  obtain ⟨before, endAt, path, dec, step, site, thread, restore, result, same⟩ := ret
  have effect := same.trans mem
  obtain ⟨head, empty⟩ := h.emptyTop wrong
  refine ⟨endAt, ⟨back, via, before, endAt, path, dec, step, rfl⟩, site, thread.trans tls,
    restore, result, effect, ?_, effect.symm ▸ failedStack h.pair (by simp),
    effect.symm ▸ head, effect.symm ▸ empty, effect.symm ▸ saved⟩
  have gap : DisjointRead (sp - 8) 8 (registers 9) 4 :=
    separate (by decide) (by decide) (by decide)
  rw [same, mem, failedMemory, gap.read_store]
  have offset (i : Nat) : registers 9 + BitVec.ofNat 64 i - registers 9 = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, offset, ↓reduceIte]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
