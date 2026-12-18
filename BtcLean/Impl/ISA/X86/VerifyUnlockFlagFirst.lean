import BtcLean.Impl.ISA.X86.VerifyUnlockFlagGrant

/-!
  # The measured signature length at the backup allocation

  The real +1302 return is followed by a 24-byte clear in
  the new array and a second CALL. Its byte count comes from
  the occupied signature slot in the original array.

  Checked claims:
  * The allocator sees the exact nonempty payload size and both vector cursors.
  * The destination is cleared before the linked call.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.Btcd.RiscV (storeLE)
open Core.SequencePool (headers)
open VerifyWitness (resume)

namespace Backup

/-- The source vector advances in lockstep with the destination array. -/
def source (second : Bool) : Word :=
  if second then Core.SequencePool.headers 2 + 24 else Core.SequencePool.headers 2

/-- The checked loop body at its shared payload allocation site. -/
structure Pending (second : Bool) (n : Nat) (b c : State) : Prop where
  /-- The loop advances from the actual prior call or comparison. -/
  path : CheckedTrace permissions b c
  /-- The pushed link and operand identify the allocator call. -/
  call : CopyCall permissions coreAMD64VerifyScriptBase sp 1342 (word n) c
  /-- The thread, frame and status pointer survive. -/
  caller : c.fsBase = 0x6000 ∧ c.regs 5 = sp + 2624 ∧ c.regs 15 = registers 9
  /-- The source, destination and whole-array pointer remain distinct. -/
  slots : c.regs 3 = source second ∧ c.regs 13 = cursor second ∧ c.regs 14 = vector
  /-- The callee-saved length controls the return path. -/
  size : c.regs 12 = word n
  /-- The current header contains three zeros before allocation. -/
  cleared : Core.Output.Header c.mem (cursor second) 0 0 0
  /-- Only the current header and the call link were written. -/
  memory : c.mem = storeLE 8 (StackCopy.cleared b.mem (cursor second)) (sp + 1864#64)
    (coreAMD64VerifyScriptBase + 1342)

variable {sig pk : List UInt8} {empty : Bool} {b c : State}

/-- The returned header pointer drives the first clear and the
signature slot supplies the actual positive allocation size. -/
theorem firstCall
    (h : FlagStack flags signature key ptr address (flagMemory m empty sig pk) t)
    (small : pk.length ≤ 10000) (size : signature.length ≤ 520)
    (request : SavedPairRequest t s) (reply : Granted 1302 vector 48 s b) :
    ∃ c, Pending false signature.length b c := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨_, ⟨image, ex, _⟩, span⟩ := Split.caller (sig := sig) small
  have prior : Mapped coreAMD64VerifyScriptBase verdictCode t.mem := h.frame.2 image ex span
  have loaded := Eval.preserve request.path prior ex
  rw [← reply.memory] at loaded
  have saved := reply.keep.2.2.2.1
  have index := (saved 3 (by decide)).trans request.saved.2.2
  have bp := (saved 5 (by decide)).trans request.saved.1
  have endAt := request.bounds.1
  have src := VectorFrame.header request.writes
    (separate (by decide) (by decide) (by decide) :
      DisjointRead sp 1920 (Core.SequencePool.headers 2) 24)
    h.main.storage.1.head.1
  have order : readLE b.mem (sp + 1904#64) 8 ≠ b.regs 3 := by
    rw [reply.memory, endAt, index]
    decide
  have phase := requestCopyPayload (f := b.flags) (fs := b.fsBase)
    (n := signature.length) (buf := ptr) loaded (readable (by decide))
    (writable (by decide) (by decide)) reply.rsp bp order
    (by rw [index]; exact readable (by decide))
    (by rw [reply.value]; exact vectorFresh.2.1.field 0 24 (by decide))
    h.main.storage.2.1.head.1 size (by rw [reply.memory, index]; exact src.1)
    (by rw [reply.memory, index]; exact src.2.1) (by decide) ex
  rw [← reply.pc] at phase
  obtain ⟨_, c, path, pc, tls, top, frame, status, old, dst, vec, len, arg,
    link, read, mem⟩ := phase
  have trace : CheckedTrace permissions b c := path
  have alloc := request.call.2.1
  have exe := request.call.2.2.1
  have same : c.pc = s.pc := pc.trans request.call.1.symm
  rw [← reply.memory] at alloc
  rw [reply.value] at mem
  refine ⟨c, trace, ⟨pc, ?_, same ▸ exe, top, by rw [top]; decide, read, link, arg⟩,
    ⟨tls.trans (reply.keep.2.2.1.trans request.tls), frame,
      status.trans ((saved 15 (by decide)).trans request.saved.2.1)⟩,
    ⟨old.trans index, dst.trans reply.value, vec.trans reply.value⟩,
    len, ?_, mem⟩
  · rw [same]
    exact Eval.preserve trace alloc exe
  rw [mem]
  exact copyCleared (separate (by decide) (by decide) (by decide))

end Backup

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
