import BtcLean.Impl.ISA.RV64.VerifyKeyHashActive
import BtcLean.Impl.ISA.RV64.VerifyVectorPlacedStore

/-!
  # The interpreter at a reachable vector stack

  Checked claims:
  * The occupied items and saved loop state determine the live register layout.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word}
open Core.SequencePool (reader)
variable {hash : List UInt8} {array : Word}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open BtcLean.Impl.ISA.SpendImages
open Eval.Payload.Sequence (Registers)
open Core.StackItems (Items)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At the next token the same interpreter owns the stack and
the reusable twenty-byte reader. Keep the stack depth separate
from the number of charged operations and the byte cursor. -/
structure VectorActive (hash : List UInt8) (items : Items) (array : Word)
    (position count : Nat) (cursor : Word) (s : State) (ctx : LoopFrame := plainLoop) : Prop where
  /-- All static bytes agree with the entry image. -/
  image : ImageAt hash s.mem
  /-- The control fields have the specified charge. -/
  control : Controls s.mem count ctx.flags
  /-- The interpreter keeps the base version in s5. -/
  baseVersion : s.regs 21 = 0
  /-- The caller passes the same stack and script objects to each iteration. -/
  caller : ∃ r, r 10 = sp + 56 ∧ r 11 = 0x3000 ∧ ctx.caller r s.mem ∧
    Registers r (child sp) (0x10000 + 25) position s.regs
  /-- The cursor names the first byte of the unread suffix. -/
  current : readLE s.mem (child sp + 208) 8 = cursor
  /-- The reader still owns its original capacity. -/
  vector : ∃ finish, Core.Output.Header s.mem (child sp + 312)
    (reader 20) finish (reader 20 + word 20)
  /-- The array, occupied slots and reader have independent backing storage. -/
  store : Eval.Payload.Initial.Slots permissions ctx.reserved s.mem (sp + 56) items array 4
    (reader 20) 20

/-- The saved caller fixes the loop registers and both argument
addresses at the current script position. -/
theorem VectorActive.regs {ctx : LoopFrame} {items : Items} {position count : Nat} {cursor : Word}
    (state : VectorActive hash items array position count cursor s ctx) :
    ∃ r, r 10 = sp + 56 ∧ r 11 = 0x3000 ∧
      Registers r (child sp) (0x10000 + 25) position s.regs := by
  obtain ⟨r, dst, obj, _, regs⟩ := state.caller
  exact ⟨r, dst, obj, regs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
