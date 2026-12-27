import BtcLean.Consensus.HeaderChain.Params
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.PowParamsAt

/-!
  # The parameters of the contextual header checks of Core on RV64

  Checked claims:
  * `ParamsAt.frozen`: the parameters survive changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The fields of `Consensus::Params` at `a` that the header checks read. -/
structure ParamsAt (p : Permissions) (a : Word) (P : HeaderChainParams) (m : Memory) : Prop where
  /-- The fields for the proof of work. -/
  pow : PowParamsAt p a P.pow m
  /-- The three heights are never written. -/
  heights : Given p 4 (a + 88#64, 44)
  /-- `BIP34Height`. -/
  bip34 : readLE m (a + 88#64) 4 = BitVec.ofNat 64 P.version.bip34Height
  /-- `BIP65Height`. -/
  bip65 : readLE m (a + 124#64) 4 = BitVec.ofNat 64 P.version.bip65Height
  /-- `BIP66Height`. -/
  bip66 : readLE m (a + 128#64) 4 = BitVec.ofNat 64 P.version.bip66Height
  /-- The heights fit signed numbers of 32 bits. -/
  small : P.version.bip34Height < 2 ^ 31 ∧ P.version.bip65Height < 2 ^ 31 ∧
    P.version.bip66Height < 2 ^ 31

variable {p : Permissions} {m heap : Memory} {a : Word} {P : HeaderChainParams}

/-- The parameters survive changes of writable bytes. -/
theorem ParamsAt.frozen (h : ParamsAt p a P m) (keep : Frozen p m heap) : ParamsAt p a P heap := by
  obtain ⟨pow, heights, bip34, bip65, bip66, small⟩ := h
  have ⟨shown, fixed⟩ := heights
  have cells := fixed_copy keep fixed
  exact ⟨pow.frozen keep, heights, by rv_fact, by rv_fact, by rv_fact, small⟩

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
