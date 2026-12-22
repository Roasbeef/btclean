import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupPopRelease

/-!
  # The matching key hash returns to the checked loop

  The successful Boolean pop uses the original interpreter
  and does not touch the reserved stack. The depth check
  finishes with both unlocked operands in the active array.

  Checked claims:
  * A match reaches EvalScript +723 with operation count three.
  * The reader is empty and the next byte is OP_CHECKSIG.
  * Both frames, flags, checker, witness pointer and conditional copy survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)

open Core.StackItems (Items)

set_option maxRecDepth 65536

variable {s t u : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackCopy (DataAllocation)

variable {flags : Script.Flags} {hash signature key : List UInt8} {address array fresh a : Word}
  {target out entry next back : State} {items : Items}

/-- The checked Boolean pop and depth test restore the original
two-item stack with one unread opcode and its empty reader. -/
structure Matched (flags : Script.Flags) (signature key : List UInt8) (array ptr address : Word)
    (s target t checked : State) : Prop where
  /-- The matching byte was released before checking the stack depth. -/
  via : ∃ back, BooleanRelease signature key array ptr address t back ∧
    CheckedTrace permissions back checked
  /-- Control reaches the ordinary position increment. -/
  pc : checked.pc = coreAMD64EvalScriptBase + 723
  /-- The original segment base survives. -/
  tls : checked.fsBase = 0x6000
  /-- The script and frame registers retain their caller values. -/
  regs : Eval.Live sp (registers 6) checked.regs
  /-- The stack again owns the signature and public key. -/
  stack : MainStack permissions live checked.mem sp array 4 [(ptr, signature), (address, key)]
  /-- The same reader allocation survives. -/
  space : DataAllocation
    (Eval.Payload.Sequence.occupied live array 4 [(ptr, signature), (address, key)])
    permissions (reader 20) 20
  /-- The reader has no current data and retains capacity 20. -/
  readerAt : Core.Output.Header checked.mem (sp + 288#64) (reader 20) (reader 20) (reader 20 + 20)
  /-- Both sets of caller saves are intact. -/
  caller : Original flags signature key s checked.mem
  /-- The external reads and interpreter frame are preserved. -/
  reads : ComparedReads target.mem checked.mem
  /-- The branch charged precisely three non-push opcodes. -/
  count : (readLE checked.mem (sp + 100#64) 4).truncate 32 = 3
  /-- The next cursor points to the script's final byte. -/
  iter : readLE checked.mem (sp + 184#64) 8 = data + 24
  /-- The only remaining opcode is OP_CHECKSIG. -/
  rest : Core.ScriptRange checked.mem (data + 24) (data + 25) [172]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every matching comparison pops the Boolean, passes the depth
test and leaves the original operands ready for OP_CHECKSIG. -/
theorem BooleanTest.pass
    (test : BooleanTest hash signature key array ptr address target u t)
    (released : ReleasedOperands hash signature key ptr address array fresh target out u)
    (handler : EqualAt hash array items next entry target)
    (caller : Original flags signature key s t.mem) (size : hash.length = 20)
    (same : Hash160.hash160 key = hash) :
    ∃ checked, Matched flags signature key array ptr address s target t checked := by
  obtain ⟨back, pop⟩ := test.pop handler size same
  have keep := pop.reads test.reads
  have stack := test.main pop
  have saved : Original flags signature key s back.mem :=
    caller.after fun _ _ gap => pop.read gap.2.1 (gap.2.2.2.2.1.storeField 8 8 (by decide))
  obtain ⟨checked, path, pc, mem, tls, regs⟩ := pop.depth handler keep stack size
  refine ⟨checked, ⟨back, pop, path⟩, pc, tls, regs, mem.symm ▸ stack,
    released.readerSpace, ?_, mem.symm ▸ saved, mem.symm ▸ keep, ?_, ?_, ?_⟩
  · rw [mem]
    apply handler.empty.after
    intro i hi
    rw [BitVec.add_assoc]
    rw [← BitVec.ofNat_add]
    exact keep.2 _ _ (by rw [BitVec.toNat_ofNat]; omega)
  · rw [mem, keep.2 _ _ (by decide), handler.count]
  · rw [mem, keep.2 _ _ (by decide), handler.iter]
  rw [mem]
  apply test.rest.after
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  have eq := pop.read (a := data + 24) (n := 1)
    (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
