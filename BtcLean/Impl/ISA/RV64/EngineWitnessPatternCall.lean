import BtcLean.Impl.ISA.RV64.EngineWitnessLegacyRemoval
import BtcLean.Impl.ISA.RV64.ExecuteByteJump

/-!
  # The actual RV64 call to pushEncoding

  Checked claims:
  * The matched input's original signature reaches pushEncoding,
    with the final method byte, length and backing capacity.
  * The removal helper spills its link and the full script header.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}

/-- removeSignature reserves 56 bytes below the incoming frame. -/
def patternEntrySP : Word := removalSP - 56

/-- The linked call forwards the original signature and saves the
script in the three argument slots above the incoming link. -/
structure PatternCall (j k : State) : Prop where
  /-- The prologue and call execute on the checked image. -/
  trace : CheckedTrace permissions j k
  /-- The encoder starts at its actual first instruction. -/
  pc : k.pc = btcdRV64PushEncodingBase
  /-- The encoder returns to the next removal instruction. -/
  link : k.regs 1 = btcdRV64RemoveSignatureBase + 68
  /-- The call uses the removal frame. -/
  stack : k.regs 2 = patternEntrySP
  /-- The same goroutine remains active. -/
  thread : k.regs 27 = 0x6000
  /-- The signature header is forwarded intact. -/
  args : k.regs 10 = j.regs 13 ∧ k.regs 11 = j.regs 14 ∧ k.regs 12 = j.regs 15
  /-- Only the actual five words are written. -/
  mem : k.mem = removeSaved j.mem patternEntrySP j.regs
  /-- The link to the base method is saved below the arguments. -/
  outer : readLE k.mem patternEntrySP 8 = btcdRV64BaseSigVerifierVerifyBase + 54
  /-- The complete locking script header is saved for findAndDelete. -/
  script : SliceAt k.mem (patternEntrySP + 64) 0x9000 25 25

/-- All writes are enclosed in a 96-byte span around the new frame. -/
theorem PatternCall.frame (call : PatternCall j k) :
    Framed j.mem k.mem patternEntrySP 96 := by
  rw [call.mem]
  exact removeSaved_frame

/-- The removal helper preserves all caller-protected reads. -/
theorem PatternCall.kept (call : PatternCall j k) :
    Core.Heap.Preserved live old 296 j.mem k.mem :=
  fun _ _ held safe => call.frame _ _ (outside (by decide) (by decide) held safe)

/-- The real guard check reserves the removal frame and reaches
pushEncoding with the complete signature and the original script saved. -/
theorem RemovalCall.pattern (call : RemovalCall m h signature t x j) :
    ∃ k, PatternCall j k := by
  have image := call.code 5 rfl
  obtain ⟨k, trace, pc, link, sp, g, ptr, len, cap, mem⟩ :=
    removeEncode (r := j.regs) (sp := patternEntrySP) image.1 image.2.1
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (writable (by decide) (by decide)) (by decide) (call.stack.trans (by decide))
      (by rw [call.thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [call.thread, call.guard, call.stack]; decide)
  rw [← call.pc] at trace
  refine ⟨k, trace, pc, link, sp, g.trans call.thread, ⟨ptr, len, cap⟩, mem, ?_, ?_⟩ <;>
    rw [mem, removeSaved]
  · rw [show patternEntrySP + 0 = patternEntrySP by decide]
    rw [DisjointRead.read_store, DisjointRead.read_store, DisjointRead.read_store,
      DisjointRead.read_store, Scan.read_eight, call.link] <;>
      exact separate (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [show patternEntrySP + 64 + 0 = patternEntrySP + 64 by decide,
      Scan.read_eight, call.program.1]
  · rw [show patternEntrySP + 64 + 8 = patternEntrySP + 72 by decide, DisjointRead.read_store,
      Scan.read_eight, call.program.2.1]
    exact separate (by decide) (by decide) (by decide)
  rw [show patternEntrySP + 64 + 16 = patternEntrySP + 80 by decide, DisjointRead.read_store,
    DisjointRead.read_store, Scan.read_eight, call.program.2.2] <;>
    exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
