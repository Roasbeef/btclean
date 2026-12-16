import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyConstants
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyFrame

/-!
  # RV64 SignatureHash input bounds

  The first comparison uses the vector endpoints from the selected
  transaction. The signed load in the checker is narrowed back to
  the unsigned input number before the unsigned length comparison.

  Checked claims:
  * Every selected input takes the in-range edge of the linked branch.
  * The argument registers, guard and saved frame are live at that edge.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

open Core.Legacy (transaction HeaderAt)

variable {r q : Nat → Word} {m : Memory} {body : TxBody} {i : Nat}

/-- An aligned word inside the transaction region has read permission. -/
theorem transactionRead {p : Word}
    (ok : p.toNat % 8 = 0 ∧ 0x2400000 ≤ p.toNat ∧ p.toNat + 8 ≤ 0x3500000) :
    DataAccess permissions.readable p 8 :=
  ⟨ok.1, EngineWitness.interval (by omega) fun _ lo hi =>
    .inr (.inr ⟨ok.2.1.trans lo, hi.trans_le ok.2.2⟩)⟩

private theorem narrowIndex (bound : i < 2 ^ 32) :
    ((word i <<< 32) >>> 32) = word i := by
  have eq (x : Word) : ((x <<< 32) >>> 32) = Core.Count.zx x := by
    unfold Core.Count.zx
    bv_decide
  rw [eq, Core.Count.zeroWord bound]

/-- The first comparison keeps every argument needed by the legacy
code, the input stride inverse, link and both platform registers. -/
def HashStarted (r q : Nat → Word) (i : Nat) : Prop :=
  q 2 = hashFrame ∧ q 8 = 0x6028 ∧ q 9 = word i ∧ q 21 = transaction ∧ q 27 = word i ∧
  q 10 = r 10 ∧ q 11 = r 11 ∧ q 14 = r 14 ∧ q 15 = r 15 ∧ q 16 = r 16 ∧ q 17 = r 17 ∧
  q 1 = r 1 ∧ q 3 = r 3 ∧ q 4 = r 4 ∧ q 18 = 0x4ec4ec4ec4ec4ec5

/-- The linked prologue saves the caller and takes the in-range input
edge for the exact input number selected by the checker. -/
theorem hashStart
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : r 2 = deleteFrame) (tx : r 12 = transaction) (index : r 13 = word i)
    (view : HeaderAt m body) (limits : Spend.TxLimits body) (valid : i < body.inputs.val.length)
    (inverse : readLE m coreRV64InverseThirteenBase 8 = 0x4ec4ec4ec4ec4ec5)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase, r, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase + 114 ∧ HashStarted r t.regs i ∧ t.mem = hashSave m r) := by
  have len := limits.inputs
  have small : i < 2 ^ 32 := by omega
  change readLE m (coreRV64SignatureHashBase + 2794046#64) 8 = _ at inverse
  change readLE m (coreRV64SignatureHashBase + (7028788#64 + -1934)) 8 = _ at cell
  rv_window mapped ex
  rv_stores mapped ex as first with [top]
  simp only [tx]
  refine ⟨transactionRead (by decide), transactionRead (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store]
  rv_stores first ex as second with []
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, inverse]
  rv_stores second ex as third with [index]
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, cell]
  rv_stores third ex as fourth with []
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, guard]
  rv_stores fourth ex as saved with []
  rw [narrowIndex small, hashInputCount view limits, ite_eq_right]
  · exact ⟨_, .refl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩, rfl⟩
  simp only [word, BitVec.toNat_ofNat, decide_eq_true_eq]
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
