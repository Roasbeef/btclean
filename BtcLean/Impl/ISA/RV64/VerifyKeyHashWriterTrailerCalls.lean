import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputsReach
import BtcLean.Impl.ISA.Core.LegacyTrailer

/-!
  # The two RV64 SHA calls after all outputs

  The original lock time is loaded with sign extension. The
  method comes from the full saved argument at offset 48. Both
  are passed by address after a four-byte stack store.

  Checked claims:
  * The linked lock-time path passes a copy of the transaction word.
  * The linked method path passes the low word of the original argument.
  * Both calls retain every nonvolatile register.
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

open BtcLean.Serialize
open Spend
variable {tx : Tx} {coin : Coin} {input : TxIn}

variable {P Q : State → Prop} {n : Nat} {size : hash.length = 20}
variable {addr ret : Word} {chunk : List UInt8}


open private narrow from BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterVersion

/-- The two final four-byte writes use these arguments and keep
the original callee saves and platform registers. -/
def TrailerCall (r : Nat → Word) (ret addr : Word) (m : Memory) (s : State) : Prop :=
  s.pc = coreRV64Sha256WriteBase ∧ s.regs 1 = ret ∧ s.regs 10 = context ∧
    s.regs 11 = addr ∧ s.regs 12 = 4 ∧ ParserKept r s.regs ∧ s.mem = m

private theorem unchanged {j d : Nat} {value : Word} (ne : j ≠ d) :
    put r d value j = r j := by simp [put_apply, ne]

/-- The caller loads lock time from the transaction and passes a
copy at offset 136, returning to the load of the signing method. -/
theorem lockTimeCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : r 2 = hashFrame) (ctx : r 20 = context) (tx : r 21 = transaction) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 710, r, m⟩
      (TrailerCall r (coreRV64SignatureHashBase + 726) (hashFrame + 136)
        (wordCopy m (transaction + 52) (hashFrame + 136))) := by
  rv_window mapped ex
  rw [top, tx, ctx]
  have field : DataAccess permissions.readable (transaction + 52) 4 := by
    refine ⟨by decide, EngineWitness.interval (by decide) fun _ lo hi => ?_⟩
    exact .inr (.inr ⟨Nat.le_trans (by decide) lo, Nat.le_trans hi (by decide)⟩)
  refine ⟨field, ?_⟩
  rv_stores mapped ex as written with []
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [unchanged]

/-- The caller reloads the original method, stores its low four
bytes at offset 128 and calls Write with that exact pointer. -/
theorem methodCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : r 2 = hashFrame) (ctx : r 20 = context)
    (method : readLE m (hashFrame + 48) 8 = 1) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 726, r, m⟩
      (TrailerCall r (coreRV64SignatureHashBase + 740) (hashFrame + 128)
        (storeLE 4 m (hashFrame + 128) 1)) := by
  rv_window mapped ex
  rw [top, ctx, method]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as written with []
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [unchanged]

/-- The four-byte local read back by Write contains method one. -/
theorem methodCopy (m : Memory) :
    readLE (storeLE 4 m (hashFrame + 128) 1) (hashFrame + 128) 4 = 1 := by
  rw [← narrow (storeLE 4 m _ _), readLE_store32]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
