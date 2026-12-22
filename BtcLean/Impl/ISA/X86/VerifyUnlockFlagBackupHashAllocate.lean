import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupHashSpace
import BtcLean.Impl.ISA.X86.VerifyUnlockShaCall

/-!
  # Allocating and initializing the flagged hash result

  The reached OP_HASH160 handler reads the occupied end from the
  main stack. R13 selects the duplicated key. The real CALL gives
  operator new the length 20 and pushes the return link at +2675.

  Checked claims:
  * The deterministic allocator returns a disjoint 20-byte slot.
  * The checked caller initializes the result and reaches the SHA context clear.
  * R13 and the locking script register retain their original values.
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

open Core.SequencePool (reader)
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (resume)

variable {flags : Script.Flags} {sig hash signature key : List UInt8} {address : Word}
  {m : Memory} {items : StackItems.Items} {req out last : State}

/-- The digest allocation and initialization use the same reached call. -/
structure Allocated (items : StackItems.Items) (v req out last : State) : Prop where
  /-- The linked CALL identifies the slot, size and return link. -/
  request : Eval.Hash.Requested permissions 0 sp 0x6000 (Core.SequencePool.headers 4) v req
  /-- The allocator replies to this request. -/
  reply : respond req = some out
  /-- The response preserves the entire saved and active caller region. -/
  abi : GetOp.Resumes (digestKeep reserved items) req out
  /-- The service returns the released 20-byte reader slot. -/
  value : out.regs 0 = reader 20
  /-- The allocator does not write any bytes at this site. -/
  mem : out.mem = req.mem
  /-- The new allocation is fresh for both stacks. -/
  space : StackCopy.DataAllocation (digestKeep reserved items) permissions (reader 20) 20
  /-- Checked stores fill the vector and place the clear arguments. -/
  ready : Eval.Hash.Ready permissions coreAMD64EvalScriptBase sp (reader 20) out last
  /-- The original stack pointer is restored. -/
  top : last.regs 4 = sp
  /-- The original guard register survives. -/
  tls : last.fsBase = 0x6000
  /-- R13 selects the copied key. -/
  slot : last.regs 13 = Core.SequencePool.headers 4 + 48
  /-- The original locking script register is unchanged. -/
  script : last.regs 12 = v.regs 12

/-- The OP_HASH160 handler reaches its SHA workspace clear with
an independently allocated and zero-filled result vector. -/
theorem AtHash.allocate (h : AtHash flags m sig hash signature key ptr address s t u v)
    (images : Images v.mem) :
    ∃ req out last, Allocated (active ptr address signature key) v req out last := by
  have entry := h.2.1.entry
  have lock := h.1.lock
  obtain ⟨req, request⟩ := entry.call lock.inputs.copy lock.program.aligned
    (old := Core.SequencePool.headers 4)
    (by rw [lock.call.2.2.2.2.2.1]; exact h.2.1.main.header) images.alloc
  have reply := digestAt request.pc request.top request.link request.size
  let items := active ptr address signature key
  let out := resume req (reader 20)
  have abi := VerifyPairExample.resumed (digestKeep reserved items) req (reader 20)
  obtain ⟨pc, rsp, thread, saved, _⟩ := id abi
  rw [request.top, request.link] at pc
  rw [request.top, BitVec.sub_add_cancel] at rsp
  obtain ⟨bp, len, slot, width, script⟩ := request.saved
  have frame := entry.2.2.2.1
  have opcode : readLE req.mem (sp + 180#64) 4 = 169 := by
    rw [request.readAt (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))]
    exact entry.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨last, ready⟩ := Eval.Hash.prepare (s := out)
    (images.path request.path).code frame.exec frame.access frame.write pc
    ((saved 5 (by decide)).trans bp) (buf := reader 20) rfl
    ((saved 3 (by decide)).trans len) ((saved 14 (by decide)).trans width)
    opcode (by decide) h.space.2.1 (bufferAway h.space (reserved.low (held (by decide))))
  exact ⟨req, out, last, request, reply, abi, rfl, rfl, h.space, ready, ready.top.trans rsp,
    ready.tls.trans (thread.trans request.tls),
    ready.slot.trans ((saved 13 (by decide)).trans slot),
    ready.script.trans ((saved 12 (by decide)).trans script)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
