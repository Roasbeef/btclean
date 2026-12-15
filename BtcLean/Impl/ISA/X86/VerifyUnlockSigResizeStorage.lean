import BtcLean.Impl.ISA.X86.VerifyUnlockSigResizePath

/-!
  # Published signature header in external storage

    The two prevector representations overlap inside the builder's local
  script. Recover the header from the exact bytes copied before the
  pointer, capacity and biased count overwrite the old inline object.

  Checked claims:
  * Allocation preserves the inlined header until its relocation.
  * Publication exposes all three fields and the same header bytes.
  * Other reads outside the object and reserved buffer are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer Earlier headers reader)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned last : State}

/-- The external script has the measured capacity and the original
header at the beginning of its allocation. -/
def GrowStorage (signature : List UInt8) (m : Memory) : Prop :=
  readLE m (pushObject + 28) 4 = word ((Spend.signatureHeader signature).length + 29) ∧
  readLE m pushObject 8 = signatureBuffer ∧
  readLE m (pushObject + 8) 4 = word (Spend.signatureCapacity
    (Script.pushEncoding signature).length) ∧
  Core.ScriptRange m signatureBuffer
    (signatureBuffer + word (Spend.signatureHeader signature).length)
    (Spend.signatureHeader signature)

/-- The header from the builder is still inline after the successful
allocation and before the checked transfer. -/
theorem Allocated.header
    (a : Allocated array ptr address signature key atPLT returned)
    (req : ResizeEntry signature stub atPLT)
    (call : PayloadCall signature ptr x stub) (cap : AtCapacity signature ptr y x)
    (h : HeaderBytes y.mem signature) (limit : signature.length ≤ 520) :
    HeaderBytes returned.mem signature := by
  have frame := a.frame req call cap
  refine ⟨(frame _ _ (separate (by decide) (by decide) (by decide))).trans h.1,
    h.2.after ?_⟩
  intro i hi
  have gap : DisjointRead (resizeSP - 8) 56 pushObject 3 :=
    separate (by decide) (by decide) (by decide)
  exact frame.byte gap (by rw [Spend.signatureHeader_length limit] at hi
                           split_ifs at hi <;> omega)

/-- The copied header survives publication together with the exact
pointer, capacity and biased count of the external script. -/
theorem PublishedHeader.storage
    (pub : PublishedHeader signature ptr returned last)
    (head : HeaderBytes returned.mem signature) (large : 27 < signature.length)
    (limit : signature.length ≤ 520) : GrowStorage signature last.mem := by
  have few : (Spend.signatureHeader signature).length ≤ 3 := by
    rw [Spend.signatureHeader_length limit]
    split_ifs <;> decide
  have bound := (Spend.signatureCapacity_bounds ((Spend.signatureGrowth limit).mpr large)
    (Spend.signatureTotal limit)).2.1
  obtain ⟨m, copied, mem⟩ := pub.stores
  have high : signatureBuffer.toNat = 0x4600000 := rfl
  rw [mem]
  unfold GrowStorage
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [published, ← Next.readFour, Btcd.RiscV.readLE_store32]
    exact (Spend.signatureWord (by omega)).1
  · simp only [published, DisjointRead.read_store
      (show DisjointRead (pushObject + 28) 4 pushObject 8 from
        separate (by decide) (by decide) (by decide)), DisjointRead.read_store
      (show DisjointRead (pushObject + 8) 4 pushObject 8 from
        separate (by decide) (by decide) (by decide)), Scan.read_eight]
  · rw [published, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      ← Next.readFour, Btcd.RiscV.readLE_store32]
    exact (Spend.signatureWord bound).1
  refine ⟨?_, by omega, ?_⟩
  · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (Spend.signatureHeader signature).length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  intro i hi
  have gap : DisjointRead pushObject 32 signatureBuffer (Spend.signatureHeader signature).length :=
    separate (by decide) (by omega) (Or.inl (by decide))
  rw [(published_frame _ _ _ _ _).byte gap hi, copied.2 i hi]
  exact head.2.contents i hi

/-- The header transfer and publication preserve reads outside the
original script object and the reserved allocation. -/
theorem PublishedHeader.keep
    (pub : PublishedHeader signature ptr returned last) (limit : signature.length ≤ 520)
    (p : Word) (k : Nat) (obj : DisjointRead pushObject 32 p k)
    (buf : DisjointRead signatureBuffer 784 p k) :
    readLE last.mem p k = readLE returned.mem p k := by
  obtain ⟨m, copied, mem⟩ := pub.stores
  have few : (Spend.signatureHeader signature).length ≤ 784 := by
    rw [Spend.signatureHeader_length limit]
    split_ifs <;> decide
  rw [mem, published_frame _ _ _ _ _ _ _ obj]
  exact copied.1 _ _ (fun i hi => few.trans (buf i hi))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
