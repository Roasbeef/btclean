import BtcLean.Impl.ISA.RV64.VerifyKeyHashHandler
import BtcLean.Impl.ISA.RV64.VerifyKeyHashAllocation
import BtcLean.Impl.ISA.RV64.EvalHashRequest

/-!
  # RV64 Core acquires the digest buffer

  The handler reads the actual three-slot header and saves the
  slot of the top key. It initializes a local vector, reaches
  operator new and receives the requested 20 bytes.

  Checked claims:
  * The allocation preserves the live signature, both keys and
    the remaining script outside the new local header.
  * The returned storage is fresh and its contents unspecified.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open Verify
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live readable writable bounded)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (protect)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reached call targets the linked operator new and returns
a separate buffer. Only the three pointer words of the local
header may have changed since entering the handler. -/
def BufferAt (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (t call out : State)
    (start : State → Prop := AtHashAt sig hash signature key ptr address array fresh) : Prop :=
    let items := [(ptr, signature), (address, key), (fresh, key)]
    let keep := protect live items array 4
    start t ∧
    CheckedTrace permissions t call ∧ call.pc = coreRV64OperatorNewBase ∧
    Text.Mapped call.pc coreRV64OperatorNew call.mem ∧
    TextAccess permissions call.pc coreRV64OperatorNew.size ∧ call.regs 10 = 20 ∧
    call.regs 1 = coreRV64EvalScriptBase + 1714 ∧ respond call = some out ∧
    GetOp.Resumes keep call out ∧ out.pc = coreRV64EvalScriptBase + 1714 ∧
    out.regs 2 = child sp ∧ out.regs 10 = reader 20 ∧
    out.regs 20 = array + 48 ∧ out.regs 8 = 20 ∧ out.regs 25 = 20 ∧
    Eval.Dup.LoopRegs t.regs out.regs ∧
    Core.Heap.Fresh keep permissions.readable permissions.writable 0 0 (reader 20) 20 ∧
    out.mem = StackCopy.clearHeader t.mem (child sp + 816) ∧
    Core.Output.Header out.mem (child sp + 816) 0 0 0 ∧
    Scan.Framed t.mem out.mem (child sp + 816) 24 ∧
    readLE out.mem (child sp + 204) 4 = 169 ∧
    Import permissions out.mem 0 sp (regs 15) VerifyWitness.fill ∧
    Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript out.mem ∧
    TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size

/-- A reached allocation preserves the saved opcode and the resolved
memset import alongside the live stack. -/
def WithBuffer (sig hash signature key : List UInt8) : Prop :=
  ∃ ptr address array fresh t call out,
    BufferAt sig hash signature key ptr address array fresh t call out

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back u v : State} {start : State → Prop}

/-- Starting at the supplied handler state, the measured allocation
resumes at +1714 with the same three live entries and a fresh 20-byte buffer. -/
theorem DigestInput.acquire (h : DigestInput hash signature key ptr address array fresh t)
    (before : start t)
    (space : Core.Heap.Fresh (protect live
      [(ptr, signature), (address, key), (fresh, key)] array 4)
        permissions.readable permissions.writable 0 0 (reader 20) 20) :
    ∃ call out, BufferAt sig hash signature key ptr address array fresh t call out start := by
  obtain ⟨pc, arg, _, _, _, code, exec, opcode, lib, ⟨r, saved, dst, state, exit, items⟩, _⟩ := h
  have header := items.header
  rw [dst] at header
  have top := state.1.1
  have stack := state.1.2.2.2.1.trans dst
  obtain ⟨call, path, target, link, length, slot, len, count, held, mem⟩ :=
    Eval.Hash.request (r := t.regs) (array := array) exit.image exit.exec
      (by rw [top]; exact writable (by decide) (by decide)) (top.symm ▸ exit.aligned)
      (by rw [stack]; exact readable (by decide)) (by rw [stack]; decide)
      (by rw [stack]; exact header.1) (by rw [stack]; exact header.2.1) arg
  rw [← pc] at path
  rw [top] at mem
  let keep := protect live [(ptr, signature), (address, key), (fresh, key)] array 4
  have back := VerifyPairExample.allocated keep call (reader 20)
  have framed : Scan.Framed t.mem call.mem (child sp + 816) 24 := by
    rw [mem]
    exact StackCopy.clearHeader_frame _ _
  refine ⟨call, allocate call (reader 20),
    before, path, target, ?_, ?_, length, link,
    VerifySequencePool.hashReply target link length, back, link,
    (held 2 (by decide)).trans top, rfl, slot, len, count, held.resume back, space,
    mem, ?_, framed, (framed _ _ (VerifyWitness.away (by decide))).trans opcode,
    afterTrace (t := call) lib path, path.mapped exit.image exit.exec.2, exit.exec⟩
  · rw [target]
    exact path.mapped code exec.2
  · rw [target]
    exact exec
  · change Core.Output.Header call.mem _ _ _ _
    rw [mem]
    simp (disch := decide) only [StackCopy.clearHeader, Core.Output.Header,
      BitVec.add_assoc, BitVec.reduceAdd, store64, DisjointRead.read_field,
      Scan.read_eight, and_true]

/-- With two unlocking pushes the linked hash handler requests
20 bytes, receives a fresh reader-pool slot and retains the
address of the top key. -/
theorem acquire {input : TxIn} {coin : Coin} {signature key : Script.Token} {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    WithBuffer input.scriptSig.code.val hash signature.data key.data := by
  obtain ⟨ptr, address, array, fresh, t, entry⟩ := enterHash seq pk size
  have input := entry.inputs
  have before := entry
  obtain ⟨_, _, _, path, step, _⟩ := entry
  obtain ⟨_, _, _, _, _, _, pushed, _⟩ := path
  have bounds : ∀ b ∈ ([(ptr, signature.data), (address, key.data)] : Core.StackItems.Items).map
      Prod.snd, b.length ≤ 520 := by
    simp [(seq.bounds key (by simp)).2, (seq.bounds signature (by simp)).2]
  have early := (VerifySequencePool.pairLayout bounded pushed rfl bounds).2.1
  have space := VerifySequencePool.hashFresh early rfl (seq.bounds key (by simp)).2 step
  exact ⟨ptr, address, array, fresh, t, input.acquire before space⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
