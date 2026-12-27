import BtcLean.Impl.ISA.RV64.SpendKeyBase

/-!
  # A concrete state for a Taproot key spend without a fetcher on RV64

  The caller passes no fetcher. The hash type of the signature must therefore
  not be ANYONECANPAY.

  Checked claims:
  * The concrete state meets all assumptions about NewEngine and Execute.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.WitnessKeyPath
open BtcLean.Script.Sighash.Taproot (anyoneCanPay)

set_option maxRecDepth 32768

variable {key sig : List UInt8} {annex : Option (List UInt8)} {flags : Script.Flags}

/-- The concrete state meets all assumptions about NewEngine and Execute. -/
theorem taprootEntry {other : Tx} {coin : TxOut} (size : key.length = 32)
    (short : sig.length ≤ 520) (small : ∀ a ∈ annex, a.length ≤ 520)
    (whole : ∀ t, sig[64]? = some t → anyoneCanPay t = false)
    (tag : ∀ a ∈ annex, a.head? = some Script.Taproot.annexTag)
    (rules : flags.p2sh = true ∧ flags.witness = true ∧ flags.taproot = true)
    (yes : Script.castToBool key = true)
    (body : other.body = keyBody key (keyWit short small .none)) :
    KeyEntry access Live Input respond arena.strict 0x10000 0x10000 0x1000 toll 600
      (keyMem key [coin] (keyWit short small .none)) (keyRegs flags 0 0) old 0x10000 0x40000400
      (arguments none_short (keyLock_short size)) flags ⟨[coin], 0, other⟩ (keyItems sig annex)
      key sig := by
  have one := none_short
  have two := keyLock_short size
  obtain ⟨args, table⟩ := key_args (flags := flags) (itab := 0) (obj := 0) size short small .none
    body (fun _ _ => rfl) (fun _ => id) (q := 0) (n := 0)
    fun kind rest found any => absurd any (by rw [parsed_all found whole]; decide)
  exact {
    taprootBase (other := other) size short small .none tag rules yes with
    fetcher := rfl
    args := args
    table := table
    later := fun vm pair main alt s ret => by
      obtain ⟨_, allocated, -, last, ok⟩ := ret
      obtain ⟨ready, left⟩ := world one two Spend.parses_nil allocated last ok
      exact ⟨ready, (key_room _).trans left,
        GoBump.strict_cached usable.1 (lt_of_lt_of_le (by decide) left)⟩ }

end BtcLean.Impl.ISA.RV64.Example
