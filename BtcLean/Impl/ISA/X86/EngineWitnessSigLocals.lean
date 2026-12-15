import BtcLean.Impl.ISA.X86.EngineWitnessVerifierClassified
import BtcLean.Impl.ISA.X86.ExecuteSigLeave

/-!
  # Preservation through the x86-64 verifier frames

  Checked claims:
  * Local writes below the enclosing dispatcher leave the caller
    and both engine objects intact.
  * The two runtime responses preserve the same reads despite
    the independent scratch regions and the fresh error target.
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


variable {f last : State}


/-- The caller and both original objects survive above the stack
scratch area and below the main item array. -/
def SigLocals (m heap : Memory) : Prop :=
  ∀ x n, Span (prior 2) x n → DisjointRead 0x7000 ((child old).toNat - 0x7000) x n →
    readLE heap x n = readLE m x n

/-- Caller preservation composes over consecutive frames. -/
theorem SigLocals.trans (one : SigLocals m heap) (two : SigLocals heap right) :
    SigLocals m right :=
  fun x n held gap => (two x n held gap).trans (one x n held gap)

/-- Changes within a verifier frame preserve these reads. -/
theorem SigLocals.frame {addr : Word} {k : Nat} (frame : Framed m heap addr k)
    (lo : 0x7000 ≤ addr.toNat) (hi : addr.toNat + k ≤ (child old).toNat) :
    SigLocals m heap := by
  intro x n _ gap
  have sub := gap.storeField (addr.toNat - 0x7000) k (by omega)
  have eq : (0x7000 : Word) + word (addr.toNat - 0x7000) = addr := by
    change word 0x7000 + word (addr.toNat - 0x7000) = addr
    simp only [word, ← BitVec.ofNat_add, Nat.add_sub_of_le lo, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  apply frame
  rw [← eq]
  exact sub

/-- The error allocation, interface classification and skip keep
every caller read outside the active stack scratch. -/
theorem Skipped.locals (skip : Skipped signature p e) (answer : ClassAnswer temp c p)
    (site : ClassifyCall a c) (fresh : FreshIssue scratch r a) : SigLocals r.mem e.mem := by
  intro x n held gap
  have saved : Span issueLive x n :=
    ⟨held.1, fun j hj => ⟨(held.2 j hj).trans_le (by decide : (window 2).toNat ≤ issuePtr.toNat),
      le_trans (by decide : issueScratch ≤ (child old).toNat - 0x7000) (gap j hj)⟩⟩
  have slot : DisjointRead issueSP 8 x n :=
    gap.storeField (issueSP.toNat - 0x7000) 8 (by decide)
  rw [skip.mem, answer.frame _ _ (fun j hj => le_trans (by decide) (gap j hj)),
    site.mem, slot.read_store, fresh.caller.2.2.2.2.2.2.2.read saved]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
