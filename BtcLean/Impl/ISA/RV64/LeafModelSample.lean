import BtcLean.Impl.ISA.RV64.LeafModelPath
import BtcLean.Script.Spend.WitnessProgram

/-!
  # A small script path spend for the RV64 example

  The leaf script is `<key> OP_CHECKSIG OP_NOT`. The witness has an empty signature,
  the leaf script, a control block and an annex. The output key does not commit to the
  leaf, because the script loop starts after the check of the commitment.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Script (SpendContext)

/-- A public key of 32 bytes. -/
def sampleKey : List UInt8 := List.replicate 32 0x11

/-- The leaf script: a push of the key, OP_CHECKSIG and OP_NOT. -/
def sampleScript : List UInt8 := 0x20 :: sampleKey ++ [0xac, 0x91]

/-- The control block for a tree with one leaf. -/
def sampleControl : List UInt8 := 0xc0 :: sampleKey

/-- The annex. -/
def sampleAnnex : List UInt8 := [0x50, 1, 2, 3]

/-- The spent output: 100000 satoshis for a Taproot program. -/
def sampleCoin : TxOut := ⟨100000, ⟨⟨0x51 :: 0x20 :: sampleKey, by decide⟩⟩⟩

/-- The input with its witness. -/
def sampleInput : SegwitInput where
  input := ⟨⟨⟨sampleKey, by decide⟩, 0⟩, ⟨⟨[], by decide⟩⟩, 0xffffffff⟩
  witness := ⟨[⟨[], by decide⟩, ⟨sampleScript, by decide⟩, ⟨sampleControl, by decide⟩,
    ⟨sampleAnnex, by decide⟩], by decide⟩

/-- The transaction: one input, and one output with an empty script. -/
def sampleTx : Tx :=
  .segwit 2 ⟨[sampleInput], by simp⟩ ⟨[⟨90000, ⟨⟨[], by decide⟩⟩⟩], by simp⟩ 0
    ⟨sampleInput, by simp, by decide⟩

/-- The spend. -/
def sampleSpend : SpendContext := ⟨[sampleCoin], 0, sampleTx⟩

/-- The spend in the memory of the example. All flags are on. The budget is 50 more than
the 77 bytes of the witness. -/
def sample : Path where
  scene := ⟨sampleTx.body, 0, sampleInput.input, sampleCoin.scriptPubKey.code.val,
    [[], sampleScript, sampleControl, sampleAnnex], [sampleCoin], false⟩
  flags := .all
  args := [[]]
  script := sampleScript
  control := sampleControl
  annex := some sampleAnnex
  leaf := Script.tapleafHash 0xc0 sampleScript
  budget := 127
  amount := 100000
  link := 0x1000

end BtcLean.Impl.ISA.RV64.Model
