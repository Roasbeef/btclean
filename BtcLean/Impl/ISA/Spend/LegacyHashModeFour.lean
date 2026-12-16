import BtcLean.Impl.ISA.Spend.KeyHashTwoPushFour
import BtcLean.Impl.ISA.Spend.LegacyHashModeBase
import BtcLean.Impl.ISA.Spend.LegacyHashModeSelected
import BtcLean.Impl.ISA.Spend.LegacyHashModeIsolated
import BtcLean.Impl.ISA.Spend.LegacyHashModeHigh
import BtcLean.Impl.ISA.Spend.LegacyHashIsolated

/-!
  # Eight successful methods and a rejected isolated SINGLE

  The same input selects the third coin and the same public key.
  The actual method byte and signature distinguish the examples.
  Each claim keeps all four returned states.

  Checked claims:
  * Eight independently signed spends reach four successful returns.
  * All four calls reject a zero scalar with the same 0x83 method.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- The last byte is the given method. The four public states
return the selected Script verdict for every scratch assignment. -/
def ModeObserved (tx : Tx) (coins : List Coin) (f : Fixture) (method : UInt8) (ok : Bool) :
    Prop :=
  f.signature.data.getLast? = some method ∧ scriptCheck .none coins 2 tx = ok ∧
  ∀ choices : X86.Verify.SequencePool.KeyHash.LegacyScratch, ∃ rv x rc xc,
    TwoPushPaths tx 2 f.input f.hash f.signature f.key
      (CheckedKeyPaths pointBytes pairBytes tx 2 f.input f.coin f.hash f.signature f.key
        method choices) ok rv x rc xc ∧ FourObserved f.hash f.key ok rv x rc xc

private theorem observed {f : Fixture} {tx : Tx} {coins : List Coin} {method : UInt8}
    {ok : Bool} {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[2]? = some f.input) (spent : coins[2]? = some f.coin)
    (strict : Der.isStrict f.signature.data.dropLast = true)
    (last : f.signature.data.getLast? = some method)
    (result : scriptCheck .none coins 2 tx = ok) : ModeObserved tx coins f method ok := by
  obtain ⟨actual, read, paths⟩ := agree_two_push_four_of_weight faithful_example weight member
    ordered selected spent f.seq f.pk f.size (fun _ _ _ => strict)
  rw [Option.some.inj (read.symm.trans last), result] at paths
  exact ⟨last, result, paths⟩

/-- A valid signature in the four-output example reaches all
four successful public returns for its actual signing method. -/
theorem ModeFields.accepted {f : Fixture} {method : UInt8} {bytes : List UInt8}
    (h : ModeFields f method bytes)
    (ok : scriptCheck .none allCoins 2 (modeTx f) = true) :
    ModeObserved (modeTx f) allCoins f method true := by
  obtain ⟨⟨_, weight, member⟩, ordered, spent, _, _, strict, last, _⟩ := h
  exact observed weight member ordered (modeTx_selected f) spent strict last ok

/-- Each of eight signed messages reaches the four public callers
with a successful result on the selected transaction input. -/
theorem mode_returns :
    ModeObserved (modeTx modeFallback) allCoins modeFallback 0 true ∧
    ModeObserved (modeTx modeStandard) allCoins modeStandard 1 true ∧
    ModeObserved (modeTx modeOmit) allCoins modeOmit 2 true ∧
    ModeObserved (modeTx modeSelected) allCoins modeSelected 3 true ∧
    ModeObserved (modeTx modeOneInput) allCoins modeOneInput 0x81 true ∧
    ModeObserved (modeTx modeOneInputOmit) allCoins modeOneInputOmit 0x82 true ∧
    ModeObserved (modeTx modeOneInputSelected) allCoins modeOneInputSelected 0x83 true ∧
    ModeObserved (modeTx modeHighBits) allCoins modeHighBits 0xff true :=
  ⟨modeFallback_accepts.2.1.accepted modeFallback_accepts.2.2,
    modeStandard_accepts.2.1.accepted modeStandard_accepts.2.2,
    modeOmit_accepts.2.1.accepted modeOmit_accepts.2.2,
    modeSelected_accepts.2.1.accepted modeSelected_accepts.2.2,
    modeOneInput_accepts.2.1.accepted modeOneInput_accepts.2.2,
    modeOneInputOmit_accepts.2.1.accepted modeOneInputOmit_accepts.2.2,
    modeOneInputSelected_accepts.2.1.accepted modeOneInputSelected_accepts.2.2,
    modeHighBits_accepts.2.1.accepted modeHighBits_accepts.2.2⟩

/-- With the same isolated SINGLE method and a zero scalar, all
four calls return a rejection on input two with an output present. -/
theorem zeroIsolated_returns :
    ModeObserved zeroIsolated zeroIsolatedCoins zeroIsolatedSource 0x83 false := by
  obtain ⟨⟨_, weight, member⟩, selected, ordered, spent, _, strict, _, last, _⟩ :=
    zeroIsolated_fields
  exact observed weight member ordered selected spent strict last zeroIsolated_rejects

end BtcLean.Impl.ISA.Spend.LegacyHashExample
