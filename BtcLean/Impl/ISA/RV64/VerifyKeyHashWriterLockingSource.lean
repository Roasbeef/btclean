import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputAmount

/-!
  # Reading the external locking script for RV64 signing

  The writer obtains the biased size twice, on either side of the
  count call. The pointer load is necessary only for nonempty scripts.

  Checked claims:
  * The active row admits both aligned reads.
  * The caller's record supplies the biased size and exact payload.
  * The external slice lies outside the receiver and nested scratch.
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
variable {body : TxBody} {i j : Nat} {bytes hash : List UInt8}
  {entry : State} {p : Word} {x : TxOut}
open BtcLean.Serialize
variable {ptr : Word} {n : Nat} {code : List UInt8}


/-- Both size loads refer to the same kind of external script,
with the actual argument available in this memory. -/
structure LockingSource (m : Memory) (p ptr : Word) (code : List UInt8) : Prop where
  /-- The complete script fits within one MiB. -/
  bound : code.length ≤ 2 ^ 20
  /-- The external size is a readable word. -/
  width : DataAccess permissions.readable (p + 28) 4
  /-- The external script starts at the stored address. -/
  address : DataAccess permissions.readable p 8
  /-- The size field includes the external-storage bias. -/
  biased : readLE m (p + 28) 4 = word (code.length + 29)
  /-- The pointer equals the installed script address. -/
  pointer : readLE m p 8 = ptr
  /-- The whole payload can be read. -/
  readable : Span permissions.readable ptr code.length
  /-- The argument does not alias the receiver. -/
  outside : DisjointRead context 104 ptr code.length
  /-- The argument stays above the SHA scratch. -/
  above : DisjointRead 0x7000 (outputFrame.toNat - 0x7000) ptr code.length
  /-- Reading the full range gives exactly the output script. -/
  payload : ShaReply.argument m ptr (word code.length) = code

/-- In every installed transaction the current output row supplies
the RV64 writer with an external script of exactly the given length. -/
theorem lockingSource (limits : Spend.TxLimits body) (active : j < body.outputs.val.length)
    (rows : Core.Legacy.BodyAt m body) :
    LockingSource m (outputRow j + 8) (Core.Legacy.dataAt 0x3000000 (Core.Legacy.locking body) j)
      body.outputs.val[j].scriptPubKey.code.val := by
  obtain ⟨row, script⟩ := rows.output j active
  obtain ⟨lo, hi, ne⟩ := Core.Legacy.outputBounds limits active
  obtain ⟨biased, pointer⟩ := row.storage ne
  have bound := lt_of_lt_of_le active limits.outputs
  have field : (outputRow j + 8).toNat = 0x2900000 + 40 * j + 8 := by
    rw [BitVec.toNat_add, outputRow, Core.Legacy.outputAddress bound,
      show (8 : Word).toNat = 8 from rfl]
    omega
  have pos : (outputRow j + 8 + 28).toNat = 0x2900000 + 40 * j + 36 := by
    rw [BitVec.toNat_add, field, show (28 : Word).toNat = 28 from rfl]
    omega
  have small : context.toNat + 104 ≤ 0x8000 := by decide
  have stack : outputFrame.toNat ≤ 0x8000 := by decide
  refine ⟨le_trans (List.le_sum_of_mem (List.mem_map.mpr
    ⟨_, List.getElem_mem active, rfl⟩)) limits.locking, ⟨by omega, ?_⟩,
    transactionRead (by omega), biased, pointer, ?_, away ?_, away ?_,
    Core.Legacy.outputPayload (x := body.outputs.val[j]) script⟩
  · exact EngineWitness.interval (by omega) fun _ a b => .inr (.inr ⟨by omega, by omega⟩)
  · exact EngineWitness.interval (by omega) fun _ a b => .inr (.inr ⟨by omega, by omega⟩)
  · omega
  change 0x7000 + (outputFrame.toNat - 0x7000) ≤ 2 ^ 64 ∧ _ ∧
    (0x7000 + (outputFrame.toNat - 0x7000) ≤ _ ∨ _ ≤ 0x7000)
  omega

/-- The RV64 word load sign-extends the size without changing it.
Subtracting 29 and zero-extending gives the original script length. -/
theorem lockingWidth (bound : n ≤ 2 ^ 20) :
    ((word (n + 29)).truncate 32).signExtend 64 = word (n + 29) ∧
    28 < (word (n + 29)).toNat ∧
    ((word (n + 29) + -29).truncate 32).signExtend 64 = word n ∧
    word n <<< 32 >>> 32 = word n := by
  have cancel : word (n + 29) + -29 = word n := by
    rw [word, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  refine ⟨Tokenizer.extend_small (by omega), ?_, ?_, ?_⟩
  · rw [word, BitVec.toNat_ofNat]
    omega
  · rw [cancel]
    exact Tokenizer.extend_small (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
