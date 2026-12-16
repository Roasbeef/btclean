import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterResetStart

/-!
  # Reset's RV64 guard and count stores

  Reset leaves the receiver buffer alone. Clearing the count makes
  it an empty stream. The checked return also restores the adjusted
  stack and reloads the caller's link from its own frame.

  Checked claims:
  * The guard check and reload resume the caller at +772.
  * The receiver has all initial words and a zero count.
  * Only private scratch and the receiver can change.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {bytes hash : List UInt8} {ret : Word} {entry : State} {body : TxBody}
open BtcLean.Sha256


/-- The final two Reset stores save the link and clear the count.
The guard matches and the checked return restores the stack. -/
theorem resetReturn
    (mapped : Text.Mapped coreRV64Sha256ResetBase coreRV64Sha256Reset m)
    (ex : TextAccess permissions coreRV64Sha256ResetBase coreRV64Sha256Reset.size)
    (top : r 2 = base) (receiver : r 10 = context) (ptr : r 13 = 0x6028)
    (link : r 1 = coreRV64SignatureHashBase + 772)
    (guard : readLE m (base + 8) 8 = readLE m 0x6028 8) :
    CheckedArrives permissions ⟨coreRV64Sha256ResetBase + 96, r, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase + 772 ∧ t.regs 2 = hashFrame ∧
      (∀ j, j ∉ [1, 2, 14, 15] → t.regs j = r j) ∧
      t.mem = shaClose m base context (coreRV64SignatureHashBase + 772)) := by
  rv_window mapped ex
  rv_stores mapped ex as written with [top, receiver, link]
  simp only [top, ptr]
  refine ⟨access (by decide), access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, guard]
  rw [ite_eq_right (by simp)]
  rv_window written ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rw [DisjointRead.read_store (away (by decide)), Scan.read_eight]
  refine ⟨_, .refl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right, ite_true]

/-- Reset yields a zero count and the initial state, with no
requirement on the receiver's old partial block. -/
theorem resetInitial (m : Memory) :
    Core.Sha.Initial (shaClose (started m) base context (coreRV64SignatureHashBase + 772))
      context := by
  constructor
  · intro i
    have fit : 4 * i.val + 4 ≤ 32 := by omega
    have count : DisjointRead (context + 96) 8 context 32 := away (by decide)
    have link : DisjointRead (base + 24) 8 context 32 := away (by decide)
    have same : readLE (shaClose (started m) base context (coreRV64SignatureHashBase + 772))
        (context + word (4 * i.val)) 4 = readLE (started m) (context + word (4 * i.val)) 4 :=
      ((count.field _ _ fit).read_store _ _).trans ((link.field _ _ fit).read_store _ _)
    rw [same]
    exact shaWords_read _ _ _
  exact readLE_store64 ..

/-- All Reset stores lie inside the local scratch or receiver. -/
theorem resetChanges (m : Memory) :
    Changes m (shaClose (started m) base context (coreRV64SignatureHashBase + 772)) := by
  intro a n low ctx
  have callee : DisjointRead base 32 a n := low.storeField 304 32 (by decide)
  have small : DisjointRead context 32 a n := fun i h => Nat.le_trans (by decide) (ctx i h)
  exact ((ctx.storeField 96 8 (by decide)).read_store _ _).trans
    (((callee.storeField 24 8 (by decide)).read_store _ _).trans
      ((shaWords_frame _ _ _ _ small).trans ((callee.storeField 8 8 (by decide)).read_store _ _)))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
