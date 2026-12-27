import BtcLean.Consensus.BlockFinality
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.ParamsAt

/-!
  # The parameters that ContextualCheckBlock of Core on RV64 reads

  Checked claims:
  * `ParamsAt.frozen`: the facts survive changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The heights in `Consensus::Params` at `a` that the function reads. -/
structure ParamsAt (p : Permissions) (a : Word) (P : ChainParams) (m : Memory) : Prop where
  /-- The heights are never written. -/
  heights : Given p 4 (a + 88#64, 52)
  /-- `BIP34Height`. -/
  bip34 : readLE m (a + 88#64) 4 = BitVec.ofNat 64 P.bip34Height
  /-- `CSVHeight`. -/
  csv : readLE m (a + 132#64) 4 = BitVec.ofNat 64 P.scriptFlags.checkSequenceVerifyHeight
  /-- `SegwitHeight`. -/
  segwit : readLE m (a + 136#64) 4 = BitVec.ofNat 64 P.scriptFlags.segwitHeight
  /-- The heights fit signed numbers of 32 bits. -/
  small : P.bip34Height < 2 ^ 31 ∧ P.scriptFlags.checkSequenceVerifyHeight < 2 ^ 31 ∧
    P.scriptFlags.segwitHeight < 2 ^ 31

variable {p : Permissions} {m heap : Memory} {a : Word} {P : ChainParams}

/-- The parameters survive changes of writable bytes. -/
theorem ParamsAt.frozen (h : ParamsAt p a P m) (keep : Frozen p m heap) : ParamsAt p a P heap := by
  obtain ⟨heights, bip34, csv, segwit, small⟩ := h
  have ⟨shown, fixed⟩ := heights
  have cells := fixed_copy keep fixed
  exact ⟨heights, by rv_fact, by rv_fact, by rv_fact, small⟩

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
