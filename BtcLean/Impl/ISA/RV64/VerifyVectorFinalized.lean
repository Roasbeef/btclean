import BtcLean.Impl.ISA.RV64.VerifyKeyHashFinalized
import BtcLean.Impl.ISA.RV64.VerifyVectorFinalize

/-!
  # Reading the SHA-256 result

  Checked claims:
  * Finalize publishes the key digest and preserves disjoint locations.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {x z : State}
variable {first : Memory}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- Both primitive calls and the checked instructions between
them leave every read outside the temporary stack range intact. -/
theorem VectorFinalizing.frames
    (entry : VectorFinalizing sig hash signature key ptr address array fresh
    first x z start) (scratch : Memory) :
    Scan.Framed z.mem (afterFinalize scratch z).mem 0x7000 3224 ∧
    Scan.Framed x.mem (afterFinalize scratch z).mem 0x7000 3224 := by
  have last : Scan.Framed z.mem (afterFinalize scratch z).mem 0x7000 3224 := by
    intro a n gap
    exact finalizeRead entry.context entry.output scratch
      (by simpa using gap.storeField 0 scratchSize (by decide))
      (gap.storeField 2984 104 (by decide)) (gap.storeField 3192 32 (by decide))
  refine ⟨last, fun a n gap => (last a n gap).trans ?_⟩
  rw [entry.mem]
  exact writeFrame entry.writing.context first a n gap

/-- Each byte of the returned temporary equals the corresponding
byte of the independent SHA-256 digest of the initial key. -/
theorem VectorFinalizing.digest
    (entry : VectorFinalizing sig hash signature key ptr address array fresh
    first x z start) (scratch : Memory) (i : Nat) (hi : i < (Sha256.sha256 key).length) :
    (afterFinalize scratch z).mem (intermediate + word i) =
      (Sha256.sha256 key)[i].toBitVec := by
  have gap : DisjointRead 0x7000 scratchSize intermediate 32 := away (by decide)
  simp only [afterFinalize, returned, entry.context, entry.output]
  exact ((scratchFrame scratch _).byte gap (hi.trans_le (Sha256.sha256_length key).le)).trans
    (entry.state.digest entry.space.2 i hi)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
