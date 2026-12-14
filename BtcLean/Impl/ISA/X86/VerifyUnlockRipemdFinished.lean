import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.Core.RipemdFinalize
import BtcLean.Impl.ISA.X86.VerifyUnlockRipemdFinalize

/-!
  # The x86-64 return from RIPEMD-160 Finalize

  The modeled method reads the received object and writes its
  twenty-byte output into the vector allocated by OP_HASH160.

  Checked claims:
  * The method resumes at the saved link with HASH160 of the public key.
  * The vector header points to exactly these twenty bytes.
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

/-- At the linked RIPEMD finalizer the receiver supplies all pending
input. The caller treats the result register of this void method as unused. -/
def ripemdFinishReply (scratch : Memory) (s : State) : Option State :=
  if s.pc = coreAMD64Ripemd160FinalizeBase then
    some (hashReturn s 0 (Core.Ripemd.finalize s.mem (s.regs 7) (s.regs 6)) scratch)
  else none

/-- The local heap vector now contains HASH160 of the key, before
any of the interpreter's three live stack items is replaced. -/
structure RipemdFinished (key : List UInt8) (scratch : Memory)
    (ripemd fin result : State) : Prop where
  /-- The service receives the actual Finalize arguments. -/
  reply : ripemdFinishReply scratch fin = some result
  /-- The caller resumes at its branch back to the main handler. -/
  pc : result.pc = coreAMD64EvalScriptBase + 9658
  /-- The stack pointer and direction flag meet the caller's ABI. -/
  top : result.regs 4 = sp ∧ result.directionFlag = false
  /-- The saved thread, frame, script and destination registers survive. -/
  saved : result.fsBase = 0x6000 ∧ result.regs 5 = sp + 1840 ∧
    result.regs 12 = ripemd.regs 12 ∧ result.regs 13 = reader 20
  /-- The destination holds every digest byte in order. -/
  digest : ∀ i (hi : i < (Hash160.hash160 key).length),
    result.mem (reader 20 + word i) = (Hash160.hash160 key)[i].toBitVec
  /-- Only the receiver, stack scratch and digest destination can differ. -/
  effects : RipemdEffects ripemd.mem result.mem

/-- The finalizer returns to the pushed link with all twenty output
bytes computed from Write's exact buffered input. -/
theorem RipemdFinishing.returned (h : RipemdFinishing key ripemd out fin) (scratch : Memory) :
    ∃ result, RipemdFinished key scratch ripemd fin result := by
  let m := Core.Ripemd.finalize fin.mem (fin.regs 7) (fin.regs 6)
  have digest : ∀ i (hi : i < (Hash160.hash160 key).length),
      m (fin.regs 6 + word i) = (Hash160.hash160 key)[i].toBitVec :=
    h.data.digest h.output.2
  have fx : RipemdEffects ripemd.mem m := by
    intro a n low ctx dst
    unfold m
    rw [h.receiver.2, h.dest]
    exact (Core.Ripemd.finalizeRead ctx dst).trans (h.effects a n low ctx dst)
  have prev := h.entry.resumed (value := 0) m scratch
  obtain ⟨pc, top, tls, df, _, bp, script, buf, _, _, frame⟩ := prev
  obtain ⟨fs, saved, idx, dst, _⟩ := h.saved
  refine ⟨hashReturn fin 0 m scratch, by rw [ripemdFinishReply, ite_eq_left h.pc],
    pc, ⟨top, df⟩, ⟨tls.trans fs, bp.trans saved, script.trans idx, buf.trans (dst.trans h.dest)⟩,
    ?_, fx.withScratch frame⟩
  intro i hi
  have gap : DisjointRead (scratchAt (sp - 8)) 4096 (reader 20) 20 :=
    separate (by decide) (by decide) (by decide)
  rw [h.dest] at digest
  exact (frame.byte gap (hi.trans_le (Hash160.hash160_length key).le)).trans (digest i hi)

/-- The header points to exactly the allocation whose twenty bytes
were set by the service. -/
theorem RipemdFinished.holds (h : RipemdFinished key scratch ripemd fin result)
    (live : RipemdLive hash signature key array ptr address fresh ripemd.mem) :
    Core.Output.Holds result.mem (sp + 960#64) (reader 20) (reader 20 + 20)
      (Hash160.hash160 key) := by
  refine ⟨?_, h.digest⟩
  rw [Hash160.hash160_length, show word 20 = 20 from rfl]
  apply live.result.after
  intro i hi
  apply h.effects
  all_goals
    refine DisjointRead.field (base := sp + 960#64) (n := 24) ?_ i 8 hi
    exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
