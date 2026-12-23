import BtcLean.Impl.ISA.X86.VerifySuffixCleanup

/-!
  # The final array release after a truncated push

  A stack may have unused slots. At the last iteration the verifier
  loads the capacity word and subtracts the array address to compute
  its delete size. Keep the state before that iteration, and forbid a
  second fetch from the service entry during the checked prefix.

  Checked claims:
  * The request carries all allocated slots, including any unused slots.
  * The actual response resumes the verifier with its false verdict,
    caller frame and thread guard intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Full

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open Tokenizer (word)
open TokenizerImages (coreAMD64SizedDeleteBase)
open SpendImages (coreAMD64VerifyScriptBase)
open KeyHash (flagRegisters)
open VerifyWitness (sp resume resume_abi)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array slot : Word} {capacity : Nat} {s call back : State}

/-- Stop the caller's checked prefix at the first visit to sized delete.
All other instruction and data permissions are unchanged. -/
def untilDelete : RV64.Permissions :=
  ⟨fun x => permissions.executable x ∧ x ≠ coreAMD64SizedDeleteBase,
    permissions.readable, permissions.writable, fun x h => permissions.protectedCode x h.1⟩

private theorem ordinary (h : CheckedTrace untilDelete s call) :
    CheckedTrace permissions s call := by
  refine Relation.ReflTransGen.mono ?_ _ _ h
  rintro a b ⟨op, n, decode, pos, ex, allowed, done, user⟩
  refine ⟨op, n, decode, pos, ⟨ex.1, fun i lt => ?_⟩, ?_, done, user⟩
  · exact ⟨(ex.2 i lt).1, (ex.2 i lt).2.1⟩
  cases op <;> exact allowed

/-- The reached final iteration issues an array release with its actual
capacity. The service returns to the same verifier with R12 still zero. -/
structure LastArray (flags : Script.Flags) (array : Word) (capacity : Nat)
    (s call back : State) : Prop where
  /-- The last payload release has just returned. -/
  pc : s.pc = coreAMD64VerifyScriptBase + 798
  /-- The thread base is the original one. -/
  tls : s.fsBase = 0x6000
  /-- The saved caller and executable bytes remain intact. -/
  env : Cleanup permissions live coreAMD64VerifyScriptBase sp s.fsBase
    0xc0ffee 0x5000 (flagRegisters flags) s.mem
  /-- The cursor is one slot short of the occupied end. -/
  leave : Leaving sp array (s.regs 14 + 24) false s.regs
  /-- The allocation extends to the caller's capacity word. -/
  limit : readLE s.mem (sp + 2000#64) 8 = array + word (24 * capacity)
  /-- All allocated slots belong to this verifier. -/
  slots : DataAllocation live permissions array (24 * capacity)
  /-- The linked call reaches sized delete for the first time on this iteration. -/
  first : CheckedTrace untilDelete s call
  /-- The checked request uses the full allocation size. -/
  request : Request permissions coreAMD64VerifyScriptBase sp 836 array
    (word (24 * capacity)) s call
  /-- The call preserves the base pointer. -/
  bp : call.regs 5 = sp + 2624
  /-- The call preserves the saved result. -/
  verdict : call.regs 12 = answer false
  /-- The installed service supplied this very reply. -/
  reply : respond call = some back
  /-- The reply respects the ABI and the live memory. -/
  abi : GetOp.Resumes live call back

/-- After the last payload, the verifier requests the allocated byte
count and receives the linked sized-delete service response. -/
theorem lastArray
    (env : Cleanup permissions live coreAMD64VerifyScriptBase sp s.fsBase
      0xc0ffee 0x5000 (flagRegisters flags) s.mem)
    (thread : s.fsBase = 0x6000) (pc : s.pc = coreAMD64VerifyScriptBase + 798)
    (leave : Leaving sp array (slot + 24) false s.regs) (cur : s.regs 14 = slot)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + word (24 * capacity))
    (slots : DataAllocation live permissions array (24 * capacity)) :
    ∃ call back, LastArray flags array capacity s call back := by
  have text : UserSpan untilDelete.executable coreAMD64VerifyScriptBase part.size := by
    have ex := env.code.2.1
    refine ⟨ex.1, fun i hi => ⟨(ex.2 i hi).1, (ex.2 i hi).2, ?_⟩⟩
    intro hit
    have neq : (coreAMD64VerifyScriptBase + BitVec.ofNat 64 i).toNat <
        coreAMD64SizedDeleteBase.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have endAt : coreAMD64VerifyScriptBase.toNat + part.size ≤
          coreAMD64SizedDeleteBase.toNat := by decide +kernel
      have small : coreAMD64SizedDeleteBase.toNat < 2 ^ 47 := by decide
      omega
    exact (Nat.ne_of_lt neq) (congrArg BitVec.toNat hit)
  obtain ⟨_, t, path, args, bp, result⟩ :=
    dropArray (p := untilDelete) (f := s.flags) (fs := s.fsBase) env.code.1 env.access
      env.write leave (by rw [cur]) slots.1.1 limit env.target text
  have entry : (⟨coreAMD64VerifyScriptBase + 798, s.regs, s.flags, s.mem, s.fsBase⟩ :
      State) = s := by rw [← pc]
  rw [entry] at path
  exact ⟨t, resume t 0, pc, thread, env, by rwa [cur], limit, slots, path,
    env.request (ordinary path) args slots.1.1, bp, result, deleteAt args.1, resume_abi _ _ _⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Full
