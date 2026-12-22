import BtcLean.Impl.ISA.RV64.VerifyBackupResultStack
import BtcLean.Impl.ISA.RV64.VerifyBackupMethodResult
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanReady

/-!
  # The actual CHECKSIG reply determines RV64 stack publication

  The interpreter consumes both operands in stack order. A false
  reply uses the spare slot. A true reply also allocates a one-byte
  payload in space recovered from the earlier digest.

  Checked claims:
  * The two paths reach the loop head with a single Boolean.
  * The same registers, saved contents and witness cursors survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (signatureBuffer)
variable {x y p final : State} {ok empty : Bool}

open Core.SequencePool (headers payload reader)
open KeyHash (trueStack falseStack FramedResult ImageAt OperandsReleased FramedDepth)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (readable)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked publication, depth check and original locking call all
refer to the same decision and interpreter frame. -/
structure ResultDepth (flags : Flags) (hash left right : List UInt8) (ptr address : Word)
    (s v z : State) (empty ok : Bool) : Prop where
  /-- The decision was read from the active CHECKSIG helper return. -/
  start : FramedResult hash left right ptr address (headers 4) ok v (lockingFrame flags s v)
  /-- The linked path takes the allocation branch exactly on true. -/
  path : if ok then FramedDepth hash left right ptr address v z (lockingFrame flags s v)
    else ∃ x, OperandsReleased left right ptr address (headers 4) v x ∧ CheckedTrace permissions x z
  /-- The depth check has reached the position update. -/
  pc : z.pc = coreRV64EvalScriptBase + 508
  /-- The loop registers survived both releases and publication. -/
  keep : Eval.Dup.LoopRegs v.regs z.regs
  /-- The caller can read the exact result stack. -/
  mem : z.mem = resultStack ok v.mem
  /-- The interpreter and service images remain loaded. -/
  image : ImageAt hash z.mem
  /-- The original verifier and optional backup remain available. -/
  caller : ReturnState flags left right s z.mem
  /-- The witness comparison still sees the selected input. -/
  view : WitnessView permissions z.mem 0x4900 empty

/-- Either helper return path releases both operands and advances
with the exact Boolean, saved caller and selected witness. -/
theorem resultDepth
    (state : FramedResult hash left right ptr address array ok v (lockingFrame flags s v))
    (saved : ReturnState flags left right s v.mem)
    (witness : WitnessView permissions v.mem 0x4900 empty)
    (origin : HandlerHistory sig hash left right ptr address array fresh out)
    (sa : left.length ≤ 520) (kb : right.length ≤ 520) (size : hash.length = 20) :
    array = headers 4 ∧ ∃ z, ResultDepth flags hash left right ptr address s v z empty ok := by
  have arr := (origin.reuse sa kb).1
  subst array
  refine ⟨rfl, ?_⟩
  have caller := saved.publish sa kb ok
  have view := resultStack_view ok witness
  cases ok
  · obtain ⟨x, released⟩ := state.consumeWith size
    obtain ⟨w, steps, here, slot, source, _, keep, same⟩ := released.selectWith state size
    obtain ⟨z, path, regs, mem, pc⟩ :=
      state.falseDepthWith size released steps keep same here slot source
    obtain ⟨_, one, two⟩ := released.path
    have loaded := (two.image (one.image state.active.image)).trace path
    change z.mem = resultStack false v.mem at mem
    exact ⟨z, state, ⟨x, released, path⟩, pc, regs, mem, loaded, mem.symm ▸ caller,
      mem.symm ▸ view⟩
  obtain ⟨z, depth⟩ := state.trueDepthWith size (origin.booleanSpace sa kb)
  have mem : z.mem = resultStack true v.mem := depth.mem
  exact ⟨z, state, depth, depth.pc, depth.kept, mem, depth.image, mem.symm ▸ caller,
    mem.symm ▸ view⟩

/-- Both observed decisions consume the operands, publish a Boolean and
reach the depth check with the original flag word and saved stack. -/
theorem MethodResult.depth
    (h : MethodResult flags hash left right ptr address array s first u y empty ok v)
    (origin : HandlerHistory sig hash left right ptr address array fresh out)
    (sa : left.length ≤ 520) (kb : right.length ≤ 520) (size : hash.length = 20) :
    array = headers 4 ∧ ∃ z, ResultDepth flags hash left right ptr address s v z empty ok := by
  exact resultDepth h.state h.caller h.view origin sa kb size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
