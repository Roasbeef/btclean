import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictRegularReturn
import BtcLean.Impl.ISA.Spend.LegacyHashAllVerdict
import BtcLean.Impl.ISA.Spend.LegacyHashIsolated

/-!
  # Strict signatures at three RV64 regular returns

  The method-one examples give opposite decisions. The isolated
  input signs only through output two and uses a zero first scalar.

  Checked claims:
  * Each selected transaction supplies a checked return and the independent verdict.
  * The actual 0x83 return restores the original registers and reports status two.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Secp256k1
open Core.SecpParse
open Spend.LegacyHashExample

set_option maxRecDepth 65536

/-- The original check, all admitted runs and a reached public
return agree on the selected transaction and terminal method. -/
def RegularExample (tx : Tx) (coins : List Coin) (f : Fixture) (method : UInt8)
    (ok : Bool) : Prop :=
  Script.scriptCheck .none coins 2 tx = ok ∧
    ∃ a b p q, StrictFields f.signature.data.dropLast a b p q ∧
      PublicRegular pointBytes pairBytes tx 2 f.input f.coin f.hash f.signature f.key
        method a b p q ok ∧
      ∃ final, RegularReturn pointBytes pairBytes tx 2 f.coin f.hash f.signature.data
        f.key.data method a b p q ok final ∧ Short.Readback ok final

private theorem regularAll {f : Fixture} {ok : Bool} (h : AllFields f)
    (test : Script.scriptCheck .none allCoins 2 f.tx = ok) :
    RegularExample f.tx allCoins f 1 ok := by
  obtain ⟨⟨_, weight, member⟩, ordered, spent, good, _, strict, last, _, _⟩ := h
  obtain ⟨a, b, p, q, pair⟩ := strictFields_of_strict strict
  have run := reachRegular_of_weight faithful_example weight member ordered f.selected spent
    f.seq f.pk f.size f.same f.good good last
    (fun h => (by decide : ¬Script.Sighash.isSingle (1 : UInt8).toUInt32) h.1) pair
  rw [test] at run
  exact ⟨test, a, b, p, q, pair, run, run.witness⟩

/-- In-range SINGLE with ANYONECANPAY reaches the measured
false return on an otherwise strict pair with a zero scalar. -/
theorem isolatedRegular :
    RegularExample zeroIsolated zeroIsolatedCoins zeroIsolatedSource 0x83 false := by
  obtain ⟨⟨_, weight, member⟩, selected, ordered, spent, good, strict, _, last, _, regular⟩ :=
    zeroIsolated_fields
  obtain ⟨a, b, p, q, pair⟩ := strictFields_of_strict strict
  let f := zeroIsolatedSource
  have run := reachRegular_of_weight faithful_example weight member ordered selected spent f.seq
    f.pk f.size f.same f.good good last regular pair
  rw [zeroIsolated_rejects] at run
  exact ⟨zeroIsolated_rejects, a, b, p, q, pair, run, run.witness⟩

/-- The same regular writer and public checker admit acceptance,
parsed rejection and a zero scalar under an isolated method. -/
theorem regularExamples :
    RegularExample signedAll.tx allCoins signedAll 1 true ∧
      RegularExample invalidAll.tx allCoins invalidAll 1 false ∧
      RegularExample zeroIsolated zeroIsolatedCoins zeroIsolatedSource 0x83 false :=
  ⟨regularAll signedAll_fields signedAll_accepts,
    regularAll invalidAll_fields invalidAll_rejects, isolatedRegular⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
