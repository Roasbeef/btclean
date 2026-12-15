import BtcLean.Impl.ISA.X86.EngineWitnessRouted

/-!
  # The x86-64 script-error target

  Checked claims:
  * The fresh 24-byte target lies after the earlier comparison Boolean.
  * The service may change every byte below the pushed link down to its guard.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

/-- The concrete script-error target starts 64 bytes after the Boolean. -/
def issuePtr : Word := window 6 + 64

/-- The two services can use the lower stack down to its guard. -/
def issueScratch : Nat := shaScratch issueSP

/-- The allocation must preserve all earlier objects and all bytes
below the new object except the services' lower stack. -/
def issueLive (x : Word) : Prop :=
  x.toNat < issuePtr.toNat ∧ issueScratch ≤ (x - 0x7000).toNat

/-- The new, aligned, writable target fits beyond the caller,
including every earlier allocation and the comparison Boolean. -/
theorem issueSpace : Allocated permissions issueLive issueSP issuePtr 24 :=
  ⟨⟨by decide, readable (by decide),
    interval (by decide) (fun _ lo _ alive => Nat.not_lt_of_le lo alive.1)⟩,
    interval (by decide) (fun _ lo hi =>
      ⟨hi.trans_le (by decide),
        .inr ⟨le_trans (by decide) lo, lt_of_lt_of_le hi (by decide)⟩⟩),
    by decide, separate (by decide) (by decide) (by decide)⟩

/-- The link, caller locals and pre-existing heap slots lie above
the service stack and precede the new target. -/
theorem issueCaller {x : Word} {n : Nat} (low : issueSP.toNat ≤ x.toNat)
    (high : x.toNat + n ≤ issuePtr.toNat) : Span issueLive x n := by
  have gap : DisjointRead 0x7000 issueScratch x n :=
    separate (by decide) (high.trans (by decide)) (.inl low)
  have held : Span (fun i : Word => i.toNat < issuePtr.toNat) x n :=
    interval (high.trans (by decide)) (fun _ _ hi => hi.trans_le high)
  exact ⟨held.1, fun i hi => ⟨held.2 i hi, gap i hi⟩⟩

/-- Arbitrary private stack writes preserve every caller-protected
input, linked image, and the non-local transaction tables. -/
theorem issueExternal (keep : Keeps issueLive m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  intro x n span gap
  exact keep.read ⟨span.1, fun i hi =>
    ⟨(span.2 i hi).1.trans_le (by decide),
      outside (by decide) (by decide) span gap i hi⟩⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
