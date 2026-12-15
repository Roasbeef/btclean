import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierRouted
import BtcLean.Impl.ISA.RV64.ExecuteClassifyCall

/-!
  # A fresh error target on RV64

  The Boolean is at the start of window six. The error allocation
  uses a separate aligned slot and leaves all six earlier windows live.

  Checked claims:
  * Twenty-four bytes are available outside every protected region.
  * The allocator protects the active caller, including its link.
  * Arbitrary scratch below the caller cannot change these bytes.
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

/-- The concrete script-error target starts 64 bytes after the Boolean. -/
def issuePtr : Word := window 6 + 64

/-- The two services can use the lower stack down to its guard. -/
def issueScratch : Nat := checkSigSP.toNat - 0x7000

/-- The allocation must preserve all earlier objects and all bytes
below the new object except the services' lower stack. -/
def issueLive (x : Word) : Prop :=
  x.toNat < issuePtr.toNat ∧ issueScratch ≤ (x - 0x7000).toNat

/-- The new, aligned, writable target fits beyond the caller,
including every earlier allocation and the comparison Boolean. -/
theorem issueSpace : Allocated permissions issueLive checkSigSP issuePtr 24 :=
  ⟨⟨by decide, readable (by decide),
    interval (by decide) (fun _ lo _ alive => Nat.not_lt_of_le lo alive.1)⟩,
    interval (by decide) (fun _ lo hi =>
      .inr ⟨le_trans (by decide) lo, lt_of_lt_of_le hi (by decide)⟩),
    by decide, separate (by decide) (by decide) (by decide)⟩

/-- The link, caller locals and pre-existing heap slots lie above
the service stack and precede the new target. -/
theorem issueCaller {x : Word} {n : Nat} (low : checkSigSP.toNat ≤ x.toNat)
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

/-- The service gets to choose every byte down to the guard but
does not get to modify the caller's link. -/
def issueStack (scratch m : Memory) : Memory :=
  fun x => if (x - 0x7000).toNat < issueScratch then scratch x else m x

/-- The chosen service stack affects only its declared interval. -/
theorem issueStack_frame (scratch m : Memory) :
    Framed m (issueStack scratch m) 0x7000 issueScratch := by
  intro x n gap
  induction n with
  | zero => simp only [readLE]
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => gap j (by omega))]
    simp only [issueStack, ite_eq_right (Nat.not_lt.mpr (gap n (by omega)))]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
