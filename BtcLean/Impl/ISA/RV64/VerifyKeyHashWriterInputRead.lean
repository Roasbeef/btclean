import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputCursor

/-!
  # The input record selected by the RV64 signing loop

  The count and position bound the computed 104-byte offset.
  The previous transaction ID goes straight to the SHA receiver.
  The output index and sequence are aligned words in the same row.

  Checked claims:
  * Every computed address is readable and cannot wrap.
  * The two words have the natural alignment required by the load.
  * The transaction ID is disjoint from the writable receiver and scratch.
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

/-- The next write may read this slice without overlapping the
receiver or any private stack area of the SHA service. -/
def Slice (ptr : Word) (n : Nat) : Prop :=
  Span permissions.readable ptr n ∧ DisjointRead context 104 ptr n ∧
    DisjointRead 0x7000 (hashFrame.toNat - 0x7000) ptr n

/-- The active 104-byte input record in the caller's vector. -/
def row (j : Nat) : Word := Core.Legacy.entry 0x2500000 104 j

/-- Each active record has its exact natural address without wrapping. -/
theorem row_address (bound : j < 2 ^ 15) :
    (row j).toNat = 0x2500000 + 104 * j := by
  rw [row, Core.Legacy.entry, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  change (0x2500000 + 104 * j % 2 ^ 64) % 2 ^ 64 = _
  omega

/-- The transaction ID may be read directly, and both the output
number and sequence word admit aligned guest loads. -/
theorem row_access (bound : j < 2 ^ 15) :
    Slice (row j) 32 ∧ DataAccess permissions.readable (row j + 32) 4 ∧
      DataAccess permissions.readable (row j + 72) 4 := by
  have addr := row_address bound
  have region : Span permissions.readable (row j) 104 := by
    refine EngineWitness.interval (by omega) fun _ lo hi => ?_
    exact .inr (.inr ⟨by omega, by omega⟩)
  have small : context.toNat + 104 ≤ 0x8000 := by decide
  have stack : hashFrame.toNat ≤ 0x8000 := by decide
  refine ⟨⟨?_, away ?_, away ?_⟩, ⟨?_, region.field 32 4 (by decide)⟩,
    ?_, region.field 72 4 (by decide)⟩
  · simpa using region.field 0 32 (by decide)
  · omega
  · change 0x7000 + (hashFrame.toNat - 0x7000) ≤ 2 ^ 64 ∧
      (row j).toNat + 32 ≤ 2 ^ 64 ∧
      (0x7000 + (hashFrame.toNat - 0x7000) ≤ (row j).toNat ∨ (row j).toNat + 32 ≤ 0x7000)
    omega
  · rw [BitVec.toNat_add, addr]
    change ((0x2500000 + 104 * j + 32) % 2 ^ 64) % 4 = 0
    omega
  rw [BitVec.toNat_add, addr]
  change ((0x2500000 + 104 * j + 72) % 2 ^ 64) % 4 = 0
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
