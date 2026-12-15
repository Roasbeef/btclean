import BtcLean.Impl.ISA.RV64.ExecuteFindCompared
import BtcLean.Impl.ISA.RV64.EngineWitnessFindResume

/-!
  # The saved RV64 position, flag and remaining length

  Checked claims:
  * The three comparison stores preserve the output header.
  * The measured byte at offset 55 is the current deletion bit.
  * Every loop write at this site is in the caller's local area.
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

/-- The destination header spans three separate stack words. -/
def FindHeader (len : Nat) (m : Memory) : Prop :=
  readLE m (findSP + 56) 8 = word len ∧ readLE m (findSP + 64) 8 = 25 ∧
    readLE m (findSP + 104) 8 = deletionPtr

/-- The stores on both comparison branches stay within the same local area. -/
theorem findTestFrame {flag : Word} :
    Framed m (findTestSaved m findSP idx flag) (findSP + 8) 112 := by
  unfold findTestSaved
  rw [show findSP + 72 = findSP + 8 + 64 by decide,
    show findSP + 55 = findSP + 8 + 47 by decide,
    show findSP + 96 = findSP + 8 + 88 by decide]
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- Saving the new cursor and residual byte count keeps the
destination pointer, length, capacity and current deletion bit. -/
theorem FindHeader.test (hdr : FindHeader len m) :
    FindLocals idx len changed (findTestSaved m findSP idx (if changed then 1 else 0)) := by
  unfold FindLocals findTestSaved
  refine ⟨?_, ?_, ?_, ?_, Scan.read_eight _ _ _, ?_⟩
  · rw [DisjointRead.read_store (by apply separate <;> decide), readByte]
    cases changed <;> rfl
  · iterate 3 rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact hdr.1
  · iterate 3 rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact hdr.2.1
  · iterate 2 rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight _ _ _
  iterate 3 rw [DisjointRead.read_store (by apply separate <;> decide)]
  exact hdr.2.2

/-- The next comparison can reuse the same destination header. -/
theorem FindLocals.header (saved : FindLocals idx len changed m) : FindHeader len m :=
  ⟨saved.2.1, saved.2.2.1, saved.2.2.2.2.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
