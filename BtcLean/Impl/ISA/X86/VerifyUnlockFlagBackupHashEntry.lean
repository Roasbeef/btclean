import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupHashLoop

/-!
  # OP_HASH160 dispatch after the flagged key duplication

  The second width-one read uses the same end pointer and table
  as the first. The interpreter now has two charged operations,
  all three input slots and the original caller's flags.

  Checked claims:
  * A checked path advances the cursor to the third locking byte.
  * The handler at +2564 sees opcode 169 and both stack states.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)
open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {sig tail signature key : List UInt8} {address : Word}
  {m : Memory} {empty : Bool}

/-- The position increment, second reader and table dispatch
lead from the OP_DUP result to the linked OP_HASH160 handler. -/
structure HashDispatched (flags : Script.Flags) (signature key tail : List UInt8)
    (ptr address : Word) (s u v : State) : Prop where
  /-- All instructions from the position increment are checked. -/
  path : CheckedTrace permissions u v
  /-- Opcode 169 is charged and the cursor has advanced by two bytes. -/
  entry : Eval.Hash.Entered permissions (0 + coreAMD64EvalScriptBase) sp 0x6000
    (registers 9) (0 + coreAMD64VerifyScriptBase + 523) (data + 2)
    (data + word (118 :: 169 :: tail).length) s.regs u.mem v
  /-- All four input slots refer to the same locking call. -/
  inputs : Eval.InputSlots v.mem sp data (s.regs 1) s.regs
  /-- The unchanged flag spill still records all caller flags. -/
  flagsWord : (readLE v.mem (sp + 104#64) 4).truncate 32 = Spend.coreFlagWord flags
  /-- The active stack has three owned payloads and a spare slot. -/
  main : MainStack permissions reserved v.mem sp (Core.SequencePool.headers 4) 4
    [(ptr, signature), (address, key), (Core.SequencePool.payload 2, key)]
  /-- The verifier's saved state survives dispatch. -/
  saved : SavedCopy flags signature key v.mem
  /-- The unread suffix begins at the third locking byte. -/
  view : ScriptRange v.mem (data + 2) (data + word (118 :: 169 :: tail).length) tail
  /-- The counter and resolved bulk-copy import remain valid. -/
  supply : Supply v.mem 3

/-- Reading OP_HASH160 after the checked OP_DUP enters the real
handler with the key copy and the unread suffix unchanged. -/
theorem ThroughDup.hash
    (h : ThroughDup flags sig (169 :: tail) signature key ptr address
      (flagMemory m empty sig (118 :: 169 :: tail)) s t u)
    (small : (118 :: 169 :: tail).length ≤ 10000) :
    ∃ v, HashDispatched flags signature key tail ptr address s u v := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨last, reader⟩ := h.reader
  have prog := h.lock.program
  have fits : 1 + (169 :: tail).length ≤ (118 :: 169 :: tail).length := by simp [Nat.add_comm]
  obtain ⟨_, x, step, decoded⟩ :=
    h.copy.done.readNext last prog.object.1 prog.size prog.ptr reader h.copy.view
      (prog.script.1.field 1 _ fits) (.inr (by decide))
  have table := Dup.tableFor (sig := sig) small
  obtain ⟨image, safe, child, _⟩ :=
    DupTable.atCall (r := flagRegisters flags) table h.lock.frame.1 h.lock.call
  have lookup : Mapped (0 + coreAMD64EvalScriptBase + 1094 + 0x45e312#64)
      coreAMD64EvalDispatch u.mem := by
    intro i hi
    have eq := h.reads _ _ (table.2.1.field i 1 (by omega))
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    refine Eq.trans ?_ (image i hi)
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  have depth := h.lock.inputs.copy.depth
  obtain ⟨_, v, jump, entered⟩ := Eval.Hash.enter h.copy.done step decoded
    reader.key.2.1 lookup (Eval.Numeric.childGap depth child) safe.1 (readable (by decide))
  have path := step.trans jump
  have endAt : data + 1 + 1 = data + 2 := by decide
  rw [endAt] at entered
  have writes := entered.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have inputs := loopInputs writes h.copy.inputs
  have rest := h.copy.view.drop (k := 1) (by simp)
  refine ⟨v, path, entered, inputs, inputs.2.2.2.trans h.lock.flagsWord,
    loopMain writes h.copy.main, h.copy.saved.loop writes, rest.after ?_,
    h.copy.supply.path path⟩
  have fit : 2 + tail.length ≤ (118 :: 169 :: tail).length := by
    simp only [List.length_cons]
    omega
  intro i hi
  exact writes.byte ((Eval.Numeric.childGap depth h.lock.inputs.script.2.1).field 2 _ fit)
    (prog.script.1.field 2 _ fit) hi

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
