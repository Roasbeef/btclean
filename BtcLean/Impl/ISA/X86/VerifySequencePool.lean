import BtcLean.Impl.ISA.X86.VerifySequencePoolCaller
import BtcLean.Impl.ISA.X86.VerifySequencePoolRuntime
import BtcLean.Impl.ISA.Spend.SequenceAgreement
import BtcLean.Impl.ISA.Spend.PushLimitAgreement

/-!
  # A concrete x86-64 Core caller for arbitrary push sequences

  The caller supplies empty unlocking bytes, the selected locking
  bytes, a zero flags word and an unused non-null witness pointer.
  One external service covers all admitted calls. The checked spend
  theorems still distinguish depths up to 1,000 from exactly 1,001.

  Checked claims:
  * The ordinary verifier entry follows from the sequence and size bounds.
  * The same concrete caller supplies the excess-depth entry.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (UserPermit)
open Core.StackItems (Items withItems withRegion)
open Core.SequencePool
open VerifyWitness (sp low resume regs)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable {bytes : List UInt8} {tokens : List Script.Token}

private theorem source (small : bytes.length ≤ 10000) :
    Span live data bytes.length ∧ DisjointRead low 136 data bytes.length ∧
      UserSpan permissions.readable data bytes.length := by
  have loc : data.toNat = 0x10000 := rfl
  have base : low.toNat = 0x27538 := rfl
  exact ⟨held (by omega), separate (by decide) (by omega) (.inr (by omega)),
    readable (by omega)⟩

/-- The verifier's ordinary sequence contract holds for the loaded
program, with every required response supplied by the concrete service. -/
theorem entry (seq : Spend.PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (limit : tokens.length ≤ 1001) (witness : List (List UInt8)) :
    SequenceEntry permissions live live respond (memory bytes) registers .unknown 0 sp low
      0x6000 0x5000 move data (data + word bytes.length) bytes tokens .none witness := by
  obtain ⟨span, gap, access⟩ := source small
  exact ⟨0xc0ffee, context small, ready small, rfl, incoming small, rfl, rfl,
    empty small, locking small, span, gap, access, held (by decide +kernel), resources small,
    held (by decide +kernel), suffix small witness,
    (runtime (r := registers) (supply small) rfl seq limit).1⟩

/-- The first excess push uses the same script bytes and responder.
Its caller status is disjoint from the entire helper frame. -/
theorem entryLimit (seq : Spend.PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (limit : tokens.length ≤ 1001) (witness : List (List UInt8)) :
    ExcessEntry permissions live live respond (memory bytes) registers .unknown 0 sp low
      0x6000 0x5000 move data (data + word bytes.length) bytes tokens .none witness := by
  obtain ⟨span, gap, access⟩ := source small
  exact ⟨0xc0ffee, context small, ready small, rfl, incoming small, rfl, rfl,
    empty small, locking small, span, gap, access, held (by decide +kernel), resources small,
    held (by decide +kernel), suffix small witness,
    fun _ => separate (by decide) (by decide) (by decide),
    (runtime (r := registers) (supply small) rfl seq limit).2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool
