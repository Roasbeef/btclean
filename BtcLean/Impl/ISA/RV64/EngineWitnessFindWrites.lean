import BtcLean.Impl.ISA.RV64.ExecuteFindEmit
import BtcLean.Impl.ISA.RV64.EngineWitnessFindAdvance

/-!
  # The saved copy state in the RV64 scan

  Checked claims:
  * The five writes leave both source slices and prior output intact.
  * The return sequence can read the original cursor, deletion bit
    and updated header after all destination writes.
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
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

variable {cut : Nat} {link : Word}

/-- The scan records its cursor and bit before saving the new output header. -/
def findSpills (m : Memory) (idx len : Nat) (changed : Bool) : Memory :=
  findAppend (findBefore m findSP idx (if changed then 1 else 0)) findSP deletionPtr len

/-- The five writes touch only the locals above the caller link. -/
theorem findSpills_frame : Framed m (findSpills m idx len changed) (findSP + 8) 112 := by
  unfold findSpills findAppend findBefore
  rw [show findSP + 55#64 = findSP + 8 + 47 by decide,
    show findSP + 80 = findSP + 8 + 72 by decide,
    show findSP + 64 = findSP + 8 + 56 by decide,
    show findSP + 104 = findSP + 8 + 96 by decide,
    show findSP + 56 = findSP + 8 + 48 by decide]
  iterate 5 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The first two stores preserve the program pointer for the address addition. -/
theorem FindView.before (view : FindView h bytes m) {flag : Word} :
    readLE (findBefore m findSP idx flag) (findSP + 128) 8 = 0x9000 := by
  unfold findBefore
  iterate 2 rw [DisjointRead.read_store (by apply separate <;> decide)]
  exact view.slots.2.2.1

/-- After copying to the new array the caller reloads the same
cursor and change bit, as well as the updated slice header. -/
theorem findSpills_read (copy : Framed (findSpills m idx len changed) heap deletionPtr 25) :
    readLE heap (findSP + 80) 8 = word idx ∧
    readLE heap (findSP + 55) 1 = (if changed then 1 else 0) ∧ FindHeader len heap := by
  unfold Framed at copy
  unfold FindHeader
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [copy]
  unfold findSpills findAppend findBefore
  refine ⟨?_, ?_, Scan.read_eight _ _ _, ?_, ?_⟩
  · iterate 3 rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight _ _ _
  · iterate 4 rw [DisjointRead.read_store (by apply separate <;> decide)]
    rw [readByte]
    cases changed <;> rfl
  · iterate 2 rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight _ _ _
  rw [DisjointRead.read_store (by apply separate <;> decide)]
  exact Scan.read_eight _ _ _

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
