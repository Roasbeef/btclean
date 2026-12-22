import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupRead

/-!
  # First OP_DUP dispatch with consensus flags

  A locking script beginning with OP_DUP uses the original jump
  table and the projected flag word. Both verifier paths supply
  the same active items and their own saved stack state.

  Checked claims:
  * The checked interpreter executes to +6656 with the first operation charged.
  * The complete consensus word, checker, suffix and both stacks survive.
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

variable {flags : Script.Flags} {signature key sig tail : List UInt8} {address : Word}
  {m : Memory} {empty : Bool}

/-- The checked first read enters the OP_DUP handler with the
complete locking input slots and both verifier stacks. -/
structure Dispatched (flags : Script.Flags) (signature key tail : List UInt8)
    (ptr address : Word) (s t : State) : Prop where
  /-- The path begins at the real second EvalScript entry. -/
  path : CheckedTrace permissions s t
  /-- The first read reaches the handler with one operation charged. -/
  entry : Eval.Dup.AtCursor permissions s.mem s.regs (0 + coreAMD64EvalScriptBase) sp
    0x6000 (registers 9) (0 + coreAMD64VerifyScriptBase + 523) (data + 1)
    (data + word (118 :: tail).length) t
  /-- The loop references and controls agree with this caller. -/
  fields : Eval.Dup.LoopData s.regs t.mem sp
  /-- The checker, execution record and script origin are still available. -/
  slots : Eval.InputSlots t.mem sp data (s.regs 1) s.regs
  /-- The 32-bit flag spill contains the entire consensus word. -/
  flagsWord : (readLE t.mem (sp + 104#64) 4).truncate 32 = Spend.coreFlagWord flags
  /-- The active two-item stack is unchanged. -/
  main : MainStack permissions live t.mem sp (Core.SequencePool.headers 2) 2
    [(ptr, signature), (address, key)]
  /-- The selector, header and saved copy agree with the same flags. -/
  saved : SavedCopy flags signature key t.mem
  /-- The remaining bytes are the exact tail of the locking script. -/
  view : ScriptRange t.mem (data + 1) (data + word (118 :: tail).length) tail
  /-- The next payload index is still two. -/
  supply : Supply t.mem 2

/-- With either P2SH bit, the first locking opcode advances
the cursor by one and dispatches through the linked table. -/
theorem Lock.dispatch
    (h : Lock flags signature key (118 :: tail) ptr address
      (flagMemory m empty sig (118 :: tail)) s)
    (small : (118 :: tail).length ≤ 10000) :
    ∃ t, Dispatched flags signature key tail ptr address s t := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have table := Dup.tableFor (sig := sig) small
  obtain ⟨image, apart, gap, read⟩ :=
    DupTable.atCall (r := flagRegisters flags) table h.frame.1 h.call
  have start : (⟨0 + coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, 0x6000⟩ : State) = s := by
    have pc := h.call.1
    rw [eval_location] at pc
    rw [← pc, ← h.call.2.1]
  have run := Eval.Dup.enterPrefix (f := s.flags) h.program small image apart
    (Eval.Numeric.childGap h.inputs.copy.depth gap) read true
  rw [start] at run
  obtain ⟨_, t, path, entered, fields, slots⟩ := run
  obtain ⟨main, saved, view⟩ := h.afterRead entered.2.2.2.2.1
  exact ⟨t, path, entered, fields, slots, slots.2.2.2.trans h.flagsWord, main,
    saved, view.drop (k := 1) (by simp), h.supply.path path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
