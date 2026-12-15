import BtcLean.Impl.ISA.RV64.EngineWitnessCloneCopied
import BtcLean.Impl.ISA.RV64.ExecuteSigningCursor

/-!
  # The copied transaction in the signing frame

  The version and lock time occupy four bytes each. Their adjacent
  padding may contain any value.

  Checked claims:
  * The two local copies reproduce all eight fields of the transaction.
  * All header stores are confined to the two signing areas.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

/-- These are the two consecutive transfers into the signing caller's frame. -/
def signingWork (m : Memory) (r : Nat → Word) : Memory :=
  copyVerifier (signingBody m signingSP r) (signingSP + 144) (signingSP + 72) 8

/-- The signing frame contains the actual copied pointer tables.
Both lengths equal the original counts, including the empty output case. -/
structure SigningFields (body : TxBody) (m : Memory) (base : Word) : Prop where
  /-- The transaction version supplies the four low bytes. -/
  version : (readLE m (base + 0) 4).truncate 32 = body.version.toBitVec
  /-- The inputs use their newly allocated table. -/
  inputs : readLE m (base + 8) 8 = TxCopy.inputTable
  /-- The input length is the number of original inputs. -/
  count : readLE m (base + 16) 8 = word body.inputs.val.length
  /-- Input capacity equals the measured count. -/
  capacity : readLE m (base + 24) 8 = word body.inputs.val.length
  /-- The second table uses the returned pointer, even when empty. -/
  outputs : readLE m (base + 32) 8 = CloneArray.outPtrs.address body.outputs.val.length
  /-- The output length is the number of original outputs. -/
  length : readLE m (base + 40) 8 = word body.outputs.val.length
  /-- Output capacity equals the measured count. -/
  room : readLE m (base + 48) 8 = word body.outputs.val.length
  /-- The final four bytes hold the original lock time. -/
  lock : (readLE m (base + 56) 4).truncate 32 = body.lockTime.toBitVec

private theorem half (m : Memory) (a : Word) :
    (readLE m a 4).truncate 32 = (readLE m a 8).truncate 32 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega)

private theorem spill {r : Nat → Word} (regs : CloneRegisters body r) :
    SigningFields body (signingBody m signingSP r) (signingSP + 144) := by
  obtain ⟨v, a, n, k, x, l, w, t⟩ := regs
  constructor
  all_goals
    simp (disch := decide) only [signingBody, BitVec.add_assoc, BitVec.reduceAdd,
      DisjointRead.read_field, v, t]
  · refine Eq.trans (readLE_store32 _ _ _) ?_
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < 64 by omega]
    simp
  exacts [(Scan.read_eight _ _ _).trans a, (Scan.read_eight _ _ _).trans n,
    (Scan.read_eight _ _ _).trans k, (Scan.read_eight _ _ _).trans x,
    (Scan.read_eight _ _ _).trans l, (Scan.read_eight _ _ _).trans w,
    (readLE_store32 _ _ _).trans (by simp)]

/-- The eight staged fields come from exactly the reached return registers. -/
theorem SigningFields.start {r : Nat → Word} (regs : CloneRegisters body r) :
    SigningFields body (signingWork m r) (signingSP + 72) := by
  have gap : DisjointRead (signingSP + 72) 64 (signingSP + 144) 64 :=
    separate (by decide) (by decide) (by decide)
  have src := spill (m := m) regs
  have get := copyVerifier_slot (signingBody m signingSP r) 8 (by decide) gap
  refine ⟨?_, (get 1 (by decide)).trans src.inputs, (get 2 (by decide)).trans src.count,
    (get 3 (by decide)).trans src.capacity, (get 4 (by decide)).trans src.outputs,
    (get 5 (by decide)).trans src.length, (get 6 (by decide)).trans src.room, ?_⟩
  · refine Eq.trans ?_ src.version
    rw [half, half (signingBody m signingSP r)]
    exact congrArg (BitVec.truncate 32) (get 0 (by decide))
  refine Eq.trans ?_ src.lock
  rw [half, half (signingBody m signingSP r)]
  exact congrArg (BitVec.truncate 32) (get 7 (by decide))

/-- The second transfer writes only the 64-byte working copy. -/
theorem signingWork_frame {r : Nat → Word} :
    Framed (signingBody m signingSP r) (signingWork m r) (signingSP + 72) 64 :=
  copyVerifier_span _ _ _ 8 8 le_rfl (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
