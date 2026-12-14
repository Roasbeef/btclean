import BtcLean.Impl.ISA.RV64.EngineWitnessDigestCall

/-!
  # Live data at the RV64 Hash160 entry

  The modeled allocation clears window four's first 20 bytes.
  In the handler the only subsequent store is the pointer to that
  object, at offset 104 from the caller's SP.

  Checked claims:
  * The allocated object starts at the saved address and remains zeroed.
  * The engine, stack headers and live caller inputs survive.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {s w : State}

variable {t : State} {a : Word} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

/-- The handler's single store preserves earlier live words outside the pointer spill. -/
theorem DigestCall.keep (call : DigestCall sig signature key w t)
    (safe : Span (prior 4) a n) (away : DisjointRead (hashBase old + 240) 8 a n) :
    readLE t.mem a n = readLE w.mem a n := by
  have held : Keeps (prior 4) w.mem (zeroDigest w.mem) := (digestResumes w).2.2.2
  rw [call.mem, hashBuffer, away.read_store]
  exact held.read safe

/-- All constructor data previously protected from the opcode frames survives. -/
theorem DigestCall.kept (call : DigestCall sig signature key w t)
    (before : Core.Heap.Preserved live old 296 m w.mem) :
    Core.Heap.Preserved live old 296 m t.mem := by
  intro a n held gap
  have prior : Span (prior 4) a n :=
    held.mono (fun _ h => h.1.trans_le (by decide : 0x4000000 ≤ (window 4).toNat))
  exact (call.keep prior (outside (by decide) (by decide) held gap)).trans (before a n held gap)

/-- Every word of the engine is as it was immediately before the allocation. -/
theorem DigestCall.engine (call : DigestCall sig signature key w t)
    (off : Word) (fit : off.toNat + n ≤ 440) :
    readLE t.mem (window 0 + off) n = readLE w.mem (window 0 + off) n := by
  have cover : Span (prior 4) (window 0) 440 := priorSpan (by decide)
  have gap : DisjointRead (hashBase old + 240) 8 (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  exact call.keep (by simpa using cover.field off.toNat n fit)
    (by simpa using gap.field off.toNat n fit)

/-- Both live stack slots, including all three fields of each header, survive. -/
theorem DigestCall.slots (call : DigestCall sig signature key w t) :
    PriorSlots (window 2) 1003 w.mem t.mem := by
  have cover : Span (prior 4) (window 2) (24 * 1003) := priorSpan (by decide)
  have gap : DisjointRead (hashBase old + 240) 8 (window 2) (24 * 1003) :=
    separate (by decide) (by decide) (by decide)
  intro i hi off fits
  exact call.keep (by simpa [StackPush.slot, word] using
    (cover.field (24 * i) 24 (by omega)).field off.toNat 8 fits)
    (by simpa [StackPush.slot, word] using
      (gap.field (24 * i) 24 (by omega)).field off.toNat 8 fits)

/-- The allocation result is saved at the caller's SP +104. -/
theorem DigestCall.saved (call : DigestCall sig signature key w t) :
    readLE t.mem (t.regs 2 + 104) 8 = window 4 := by
  rw [call.stack, call.mem, hashBuffer]
  exact Scan.read_eight _ _ _

/-- All twenty digest bytes are still zero at the Hash160 entry. -/
theorem DigestCall.zeroed (call : DigestCall sig signature key w t)
    (j : Nat) (hj : j < 20) : t.mem (window 4 + word j) = 0 := by
  have spill : Framed (zeroDigest w.mem) t.mem (hashBase old) 296 := by
    rw [call.mem, hashBuffer]
    exact Framed.write (by decide) (fun _ _ _ => rfl)
  exact (spill.byte (separate (by decide) (by decide) (by decide)) hj).trans
    (zeroDigest_at w.mem j hj)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
