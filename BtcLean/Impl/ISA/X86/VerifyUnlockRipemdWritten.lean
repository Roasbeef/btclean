import BtcLean.Impl.ISA.Core.RipemdWrite
import BtcLean.Impl.ISA.X86.VerifyUnlockRipemdWriter

/-!
  # Returning from RIPEMD-160 Write on x86-64

  The single Write consumes only half a block. Its result in RAX
  selects the receiver for the next method.

  Checked claims:
  * Write buffers the actual SHA digest with the five IV words intact.
  * The result address and private scratch obey the caller's ABI.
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

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

/-- Write reads the exact 32-byte buffer passed by the caller and
returns the receiver address as its method result. -/
def ripemdWriteReply (scratch : Memory) (s : State) : Option State :=
  if s.pc = coreAMD64Ripemd160WriteBase then
    some (hashReturn s (s.regs 7)
      (Core.Ripemd.write s.mem (s.regs 7) (s.regs 6) (s.regs 2)) scratch)
  else none

/-- The modeled Write service returns its receiver in RAX. The
receiver now contains the full intermediate SHA-256 digest. -/
structure RipemdWritten (key : List UInt8) (scratch : Memory)
    (ripemd call out : State) : Prop where
  /-- The writer's actual arguments determine the response. -/
  reply : ripemdWriteReply scratch call = some out
  /-- The method returns to the setup of Finalize. -/
  pc : out.pc = coreAMD64EvalScriptBase + 9647
  /-- The method restores its stack and the direction flag is clear. -/
  top : out.regs 4 = sp ∧ out.directionFlag = false
  /-- The original thread, frame, script and digest registers survive. -/
  saved : out.fsBase = 0x6000 ∧ out.regs 5 = sp + 1840 ∧
    out.regs 12 = ripemd.regs 12 ∧ out.regs 13 = reader 20 ∧ out.regs 14 = sp + 1712#64
  /-- RAX holds the receiver used by Write. -/
  receiver : out.regs 0 = call.regs 7 ∧ out.regs 0 = sp + 1280#64
  /-- The receiver buffers the SHA digest of the original key. -/
  data : Core.Ripemd.Buffered out.mem (out.regs 0) (Sha256.sha256 key)
  /-- Write preserves all reads outside its own frame and object. -/
  frame : ∀ a n, DisjointRead (scratchAt (sp - 8)) 4096 a n →
    DisjointRead (sp + 1280#64) 96 a n → readLE out.mem a n = readLE call.mem a n

/-- The reached Write operation buffers the whole SHA-256 digest
and resumes at EvalScript+9647 for arbitrary scratch contents. -/
theorem RipemdWriting.returned (h : RipemdWriting key ripemd back call) (scratch : Memory) :
    ∃ out, RipemdWritten key scratch ripemd call out := by
  let m := Core.Ripemd.write call.mem (call.regs 7) (call.regs 6) (call.regs 2)
  have prev := h.entry.resumed (value := call.regs 7) m scratch
  obtain ⟨pc, top, tls, df, _, bp, script, buf, mid, obj, frame⟩ := prev
  have length := Sha256.sha256_length key
  have size : call.regs 2 = word (Sha256.sha256 key).length := by rw [length]; exact h.src.2
  have data : Core.Ripemd.Buffered m (call.regs 7) (Sha256.sha256 key) :=
    Core.Ripemd.written h.init size length h.digest
  have kept : Framed call.mem m (call.regs 7) 96 := Core.Ripemd.writeFramed _ _ _ _
  rw [h.receiver] at kept
  obtain ⟨fs, saved, idx, dst, src⟩ := h.saved
  refine ⟨hashReturn call (call.regs 7) m scratch,
    by rw [ripemdWriteReply, ite_eq_left h.pc], pc, ⟨top, df⟩,
    ⟨tls.trans fs, bp.trans saved, script.trans idx, buf.trans dst,
      mid.trans (src.trans h.src.1)⟩, ⟨obj, obj.trans h.receiver⟩, ?_,
    fun a n low ctx => (frame a n low).trans (kept a n ctx)⟩
  rw [obj]
  apply data.after frame
  rw [h.receiver]
  exact separate (by decide) (by decide) (by decide)

/-- Combining the constructor frame and Write frame preserves
every byte outside the RIPEMD working regions. -/
theorem RipemdWritten.effects (h : RipemdWritten key scratch ripemd call out)
    (prior : RipemdEffects ripemd.mem call.mem) : RipemdEffects ripemd.mem out.mem := by
  intro a n low ctx dst
  exact (h.frame a n (by simpa using low.storeField 0 4096 (by decide)) ctx).trans
    (prior a n low ctx dst)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
