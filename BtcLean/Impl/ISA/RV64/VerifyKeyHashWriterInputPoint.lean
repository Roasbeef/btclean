import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputRead

/-!
  # The RV64 input transaction ID and output number calls

  The full-vector path indexes the original input vector. The
  writer keeps the record address in x23 while Write consumes
  the first 32 bytes. Only then does it load the output number.

  Checked claims:
  * The first call passes the computed address and 32 bytes.
  * The second call passes a local copy of the same row's vout.
  * Both calls preserve the input loop's registers.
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
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize

open private narrow from BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterVersion

/-- Copy a signed load into a four-byte local as the writer does. -/
def wordCopy (m : Memory) (src dst : Word) : Memory :=
  storeLE 4 m dst (((readLE m src 4).truncate 32).signExtend 64)

/-- The sign extension does not alter any byte of the stored word. -/
theorem wordCopy_read (m : Memory) (src dst : Word) :
    readLE (wordCopy m src dst) dst 4 = readLE m src 4 := by
  rw [← narrow (wordCopy m src dst), wordCopy, readLE_store32]
  have low (v : BitVec 32) : (v.signExtend 64).truncate 32 = v := by bv_decide
  rw [low, narrow]

/-- The full-vector branch passes the current row directly to SHA
and retains its address while the call is active. -/
theorem txidCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (slots : InputFields body m)
    (header : HeaderAt m body) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 312, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = coreRV64SignatureHashBase + 572 ∧
      t.regs 10 = context ∧ t.regs 11 = row j ∧ t.regs 12 = 32 ∧
      t.regs 23 = row j ∧ InputRegs q i j t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  rv_window mapped ex
  rw [top, tx]
  refine ⟨access (by decide), transactionRead (by decide), ?_⟩
  rw [slots.2.1, header.inputStart, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [offset]
  exact ⟨_, .refl, rfl, rfl, ctx, rfl, rfl, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩

/-- The txid return resumes at the output-index load. The next
SHA call consumes exactly the four copied bytes from the same row. -/
theorem voutCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (slots : InputFields body m)
    (source : r 23 = row j) (bound : j < 2 ^ 15) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 572, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = coreRV64SignatureHashBase + 588 ∧
      t.regs 10 = context ∧ t.regs 11 = hashFrame + 152 ∧ t.regs 12 = 4 ∧
      InputRegs q i j t.regs ∧ t.mem = wordCopy m (row j + 32) (hashFrame + 152)) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  rv_window mapped ex
  rw [top, source]
  refine ⟨(row_access bound).2.1, access (by decide), ?_⟩
  rw [slots.2.2.2.1]
  rv_stores mapped ex as written with []
  exact ⟨_, .refl, rfl, rfl, ctx, rfl, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
