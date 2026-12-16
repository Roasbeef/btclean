import BtcLean.Impl.ISA.X86.VerifyUnlockHashInput
import BtcLean.Impl.ISA.X86.VerifyUnlockDigest

/-!
  # The x86-64 key-hash caller before SHA-256

  The checked path includes the allocator response, initialization
  of the twenty-byte result and selection of the copied key. It
  ends before the repeated store at EvalScript+9537. No SHA output
  is assumed.

  Checked claims:
  * The caller reaches the context clear with the copied key
    readable, protected and separate from the cleared result.
  * The remaining locking script and the unlocking stack survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open Core.SequencePool (reader)
open Core.StackItems (withRegion)
open BtcLean.Impl.ISA.RV64 (Span)

private theorem suffix {buf : Word} {s t : State}
    (size : tail.length = 23)
    (ready : Eval.Hash.Ready permissions coreAMD64EvalScriptBase sp buf s t)
    (gap : DisjointRead buf 20 (data + 2) tail.length)
    (view : Core.ScriptRange s.mem (data + 2) (data + 25) tail) :
    Core.ScriptRange t.mem (data + 2) (data + 25) tail := by
  have away : DisjointRead (sp + 960#64) 24 (data + 2) tail.length := by
    rw [size]
    exact separate (by decide) (by decide) (by decide)
  rw [ready.state]
  apply view.after
  intro i hi
  have eq := Eval.Hash.outside s.mem (away.field i 1 hi) (gap.field i 1 hi)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original verifier reaches the SHA workspace with a live
copied key and the zero-filled 20-byte result allocation. -/
def ShaPrefix (sig hash signature key : List UInt8)
    (old ptr address : Word) (v : State) (array fresh : Word) (t u call out last : State) :
    Prop :=
  let m := Split.memory sig (Script.payToPubKeyHashScript hash)
  let rest := 20 :: (hash ++ [136, 172])
  let items := [(ptr, signature), (address, key), (fresh, key)]
  let keep := withRegion (withItems live items) array 96
  DupPrefix permissions live respond 0 move sp low 0x6000 0xc0ffee src
    (src + word sig.length) data (data + 25) registers .unknown m sig (169 :: rest) old 2
      [(ptr, signature), (address, key)] v ∧
  CopiedKey permissions live respond 0 move sp low 0x6000 0xc0ffee data (data + 25)
    registers m (169 :: rest) signature key old ptr address array fresh v t ∧
  CheckedTrace permissions t u ∧
  HashEntry permissions live 0 sp low 0x6000 0xc0ffee data (data + 25)
    registers m rest signature key old ptr address array fresh v t u ∧
  Eval.Hash.Requested permissions 0 sp 0x6000 array u call ∧
  respond call = some out ∧ GetOp.Resumes keep call out ∧ out.mem = call.mem ∧
  StackCopy.DataAllocation keep permissions (reader 20) 20 ∧
  Eval.Hash.Ready permissions coreAMD64EvalScriptBase sp (reader 20) out last ∧
  last.regs 4 = sp ∧ last.regs 13 = array + 48 ∧ last.fsBase = 0x6000 ∧
  UserSpan permissions.writable (last.regs 7) 104 ∧
  MainStack permissions live last.mem sp array 4 items ∧
  ShaInput permissions sp (reader 20) fresh key last ∧
  Core.ScriptRange last.mem (data + 2) (data + 25) rest ∧ Supply last.mem 3

/-- The checked path reaches the start of the SHA clear. -/
def AtSha (sig hash signature key : List UInt8) : Prop :=
  ∃ old ptr address v array fresh t u call out last,
    ShaPrefix sig hash signature key old ptr address v array fresh t u call out last

/-- For every pair of nonempty unlocking pushes and the exact
P2PKH locking program, execution arrives at the SHA clear with
the copied top payload as the readable input. -/
theorem beginSha {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    AtSha input.scriptSig.code.val hash signature.data key.data := by
  obtain ⟨old, ptr, address, v, array, fresh, t, u, call, out, path, copy, run, entry, req,
    reply, abi, space, pc, tls, rsp, bp, len, slot, width, _, result, mem, supply, _, stack,
    view, _⟩ := acquire seq pk size
  obtain ⟨s, lock, trace, entered, before, rest⟩ := entry
  have frame := entered.2.2.2.1
  have code := Eval.preserve req.path frame.image frame.exec
  rw [← mem] at code
  have opcode : readLE out.mem (sp + 180#64) 4 = 169 := by
    rw [mem, req.readAt (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))]
    exact entered.2.2.2.2.2.2.2.2.2.2.2.1
  rw [result] at space
  obtain ⟨last, ready⟩ := Eval.Hash.prepare (base := coreAMD64EvalScriptBase)
    code frame.exec frame.access frame.write pc bp result len width opcode (by decide)
    space.2.1 (bufferAway space (held (by decide)))
  have caller : Span live sp 2640 := held (by decide)
  have current := stack.afterHashFill ready caller space
  have top := ready.slot.trans slot
  have length : (20 :: (hash ++ [136, 172])).length = 23 := by simp [size]
  refine ⟨old, ptr, address, v, array, fresh, t, u, call, out, last, path, copy, run,
    ⟨s, lock, trace, entered, before, rest⟩, req, reply, abi, mem, space, ready,
    ready.top.trans rsp, top, ready.tls.trans tls, ?_, current, current.shaInput top caller space,
    suffix length ready (bufferAway space (held (by rw [length]; decide))) view,
    supply.path ready.path⟩
  rw [ready.dst]
  exact frame.write.field 1488 104 (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
