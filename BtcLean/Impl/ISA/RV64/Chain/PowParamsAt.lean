import BtcLean.Consensus.Pow.Params
import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.RV64.Chain.SetCompact
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # The proof-of-work parameters in the memory of Core

  Core reads the limit, the flags and the times of the difficulty rule from
  the object `Consensus::Params`. The node writes it at the start and never
  changes it.

  Checked claims:
  * `PowParamsAt.frozen`: the parameters survive changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (PowParams)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

/-- The proof-of-work fields of `Consensus::Params` at `a`. -/
structure PowParamsAt (p : Permissions) (a : Word) (params : PowParams) (m : Memory) : Prop where
  /-- The fields are never written. -/
  fields : Given p 8 (a + 216#64, 56)
  /-- The largest target. -/
  limit : number m (a + 216#64) 32 = params.powLimit
  /-- `fPowAllowMinDifficultyBlocks`. -/
  minimum : readLE m (a + 248#64) 1 = flag params.allowMinDifficultyBlocks
  /-- `enforce_BIP94`. -/
  first : readLE m (a + 249#64) 1 = flag params.enforceBip94
  /-- `fPowNoRetargeting`. -/
  still : readLE m (a + 250#64) 1 = flag params.noRetargeting
  /-- `nPowTargetSpacing`. -/
  spacing : readLE m (a + 256#64) 8 = BitVec.ofNat 64 params.targetSpacing
  /-- `nPowTargetTimespan`. -/
  timespan : readLE m (a + 264#64) 8 = BitVec.ofNat 64 params.targetTimespan
  /-- A block takes some time. -/
  positive : 0 < params.targetSpacing
  /-- A period has a block. -/
  whole : params.targetSpacing ≤ params.targetTimespan
  /-- Four periods fit a signed number of 64 bits. -/
  small : params.targetTimespan < 2 ^ 60

variable {p : Permissions} {m heap : Memory} {a : Word} {params : PowParams}

/-- The parameters survive changes of writable bytes. -/
theorem PowParamsAt.frozen (h : PowParamsAt p a params m) (keep : Frozen p m heap) :
    PowParamsAt p a params heap := by
  have field (o k : Nat) (fit : o + k ≤ 56) :
      readLE heap (a + word (216 + o)) k = readLE m (a + word (216 + o)) k := by
    have := h.fields.field keep o k fit
    rwa [show 216#64 = word 216 from rfl, BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at this
  refine { h with
    limit := ?_
    minimum := (field 32 1 (by decide)).trans h.minimum
    first := (field 33 1 (by decide)).trans h.first
    still := (field 34 1 (by decide)).trans h.still
    spacing := (field 40 8 (by decide)).trans h.spacing
    timespan := (field 48 8 (by decide)).trans h.timespan }
  rw [← h.limit]
  have same (n : Nat) (le : n ≤ 32) : number heap (a + 216#64) n = number m (a + 216#64) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [number, number, ih (by omega), h.fields.byte keep (by omega)]
  exact same 32 (le_refl _)

end BtcLean.Impl.ISA.RV64.Chain
