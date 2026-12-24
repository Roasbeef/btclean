import BtcLean.Impl.ISA.X86.VerifyZeroKeyLiteralStored
import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralDepth

/-!
  # Checking the depth of the four-slot stack

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The linked depth check retains all four occupied slots and both vector pointers.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The fourth item was inserted at the checked spare slot and
the next interpreter iteration can reuse the existing reader. -/
structure ZeroKeyLiteralPlaced (hash : List UInt8) (array : Word) (items : Items)
    (loop ready placed checked : State) : Prop where
  /-- The selected commitment reached the insertion through GetScriptOp. -/
  read : ZeroKeyLiteralReady hash array items loop ready
  /-- The allocator and copy answered the actual insertion calls. -/
  push : LiteralPush hash array items ready placed
  /-- The depth branch ran on the linked interpreter. -/
  test : CheckedTrace permissions placed checked
  /-- The ordinary position update comes next. -/
  pc : checked.pc = coreAMD64EvalScriptBase + 723
  /-- The comparison left memory intact. -/
  mem : checked.mem = placed.mem
  /-- The thread base is unchanged. -/
  tls : checked.fsBase = 0x6000
  /-- The script and stack registers are live. -/
  regs : Eval.Live sp (registers 6) checked.regs
  /-- The prior counts and script object survive. -/
  frame : ZeroKeyLiteralFrame hash checked.mem
  /-- The active branch remains selected. -/
  active : (readLE checked.mem (sp + 112#64) 4).truncate 32 = -1
  /-- The position has yet to advance for this push. -/
  pos : readLE checked.mem (sp + 108#64) 4 = readLE loop.mem (sp + 108#64) 4
  /-- The cursor is at OP_EQUALVERIFY. -/
  iter : readLE checked.mem (sp + 184#64) 8 = data + 23
  /-- OP_CHECKSIG follows OP_EQUALVERIFY. -/
  rest : Core.ScriptRange checked.mem (data + 23) (data + 25) [136, 172]
  /-- The original three items and the copied commitment fill the array. -/
  stack : ItemStack permissions live checked.mem sp array 4
      (items ++ [(Core.SequencePool.payload 3, hash)])
  /-- The commitment also remains in the reusable reader. -/
  buffer : Core.Output.Holds checked.mem (sp + 288#64) (reader 20) (reader 20 + 20) hash
  /-- The reader allocation is separate from all four items. -/
  space : DataAllocation (Eval.Payload.Sequence.occupied live array 4
      (items ++ [(Core.SequencePool.payload 3, hash)]))
    permissions (reader 20) 20
  /-- The next pool index accounts for all four slots. -/
  supply : Supply checked.mem 4

/-- The linked depth check retains the published fourth item, the
prior three and the same two-byte script suffix at +723. -/
theorem checkZeroKeyLiteral
    (h : LiteralPush hash array items ready placed)
    (prior : ZeroKeyLiteralReady hash array items loop ready)
    (depth : items.length = 3) (size : hash.length = 20) :
    ∃ checked, ZeroKeyLiteralPlaced hash array items loop ready placed checked := by
  obtain ⟨frame, pos, iter, rest⟩ := updatedZeroKeyLiteral h prior size
  have stored := storedZeroKeyLiteral h prior depth size
  obtain ⟨checked, path, pc, tls, top, bp, script, mem⟩ := h.test.check
    (p := permissions) (by decide) frame.image (executable (by decide) (by decide +kernel))
  rw [ite_eq_right (by decide)] at pc
  refine ⟨checked, prior, h, path, pc, mem, tls, ⟨top, bp, script⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, stored.reader, ?_⟩
  all_goals rw [mem]
  exacts [frame, h.stack.active, pos, iter, rest,
    ⟨List.length_pos_iff.mp stored.pos, stored.fits, stored.header, stored.contents⟩,
    h.stack.reader, h.supply]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
