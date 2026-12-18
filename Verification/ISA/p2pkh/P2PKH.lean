import BtcLean.Impl.ISA.Spend.ConsensusFlags
import BtcLean.Impl.ISA.Spend.LegacyHashUnexpected
import BtcLean.Impl.ISA.Spend.LegacyHashModeFour
import BtcLean.Impl.ISA.Spend.LegacyHashEncodedFour
import Tests.PinnedFixture

/-!
  # The same P2PKH input for both native clients

  Emit the serialized transaction and every ordered spent output.
  Both clients read the exact bytes used by the independent Script
  verdict. Each row includes both client encodings of the same flags.
-/

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Impl.ISA.Spend
open LegacyHashExample Tests.PinnedFixture

private def casesToCheck : List (String × Tx) :=
  [("signed-all", signedAll.tx), ("changed-scalar", invalidAll.tx),
    ("missing-single", signedSingle.tx), ("high-s", paddedAll.tx),
    ("tiny", tinyAll.tx), ("zero", zeroAll.tx), ("order", orderAll.tx),
    ("wide-first", wideFirstAll.tx), ("wide-second", wideSecondAll.tx),
    ("long-all", laxAll.tx), ("long-single", laxSingle.tx),
    ("long-order", laxOrder.tx), ("long-malformed", laxMalformed.tx),
    ("extra-item", unexpected signedAll), ("long-extra-item", unexpected laxAll),
    ("default", modeTx modeFallback), ("all", modeTx modeStandard),
    ("none", modeTx modeOmit), ("single", modeTx modeSelected),
    ("isolated-all", modeTx modeOneInput), ("isolated-none", modeTx modeOneInputOmit),
    ("isolated-single", modeTx modeOneInputSelected), ("high-bits", modeTx modeHighBits),
    ("isolated-zero", zeroIsolated), ("mismatch", signedAll.tx)]

private def spent (name : String) : List Coin :=
  if name = "mismatch" then
    let code := payToPubKeyHashScript (List.replicate 20 0)
    let coin := signedAll.coin
    PositiveExample.coins.tail ++
      [{ coin with output := { coin.output with scriptPubKey := ⟨⟨code, by decide⟩⟩ } }]
  else allCoins

private def switches (n : Nat) : Flags :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4, n.testBit 5, n.testBit 6⟩

/-- Emit one row for each valid consensus combination on each spend. -/
def main : IO Unit := do
  for (name, tx) in casesToCheck do
    let coins := spent name
    let body := toHex (Codec.encode tx)
    let outputs := toHex (coins.flatMap fun c => Codec.encode c.output)
    for n in List.range 128 do
      let flags := switches n
      if (VerifyFlags.ofConsensus flags).ValidCombination then
        let result := scriptCheck flags coins 2 tx
        IO.println (String.intercalate "\t" [name, toString n,
          toString (btcdFlagWord flags).toNat, toString (coreFlagWord flags).toNat,
          toString result, body, outputs])
