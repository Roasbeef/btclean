import BtcLean.Impl.ISA.RV64.EngineCandidateRuntime
import BtcLean.Impl.ISA.Spend.CandidateFlags
import BtcLean.Impl.ISA.Spend.CandidateParse

/-!
  # Active P2SH rejection in the RV64 constructor

  With a matching scriptPubKey the linked code tests scriptSig for
  push-only form before parsing either script. The caller supplies the
  actual locking bytes and the scanner has a concrete allocation and
  error responder even when a token is incomplete.

  Checked claims:
  * The constructor returns a nil engine and a boxed error when
    P2SH is active, the template matches and scriptSig is not push-only.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Candidate

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Spend NewEngine WithWitness
open Tokenizer (word)

set_option maxRecDepth 65536

private theorem entryRead (a : Word) (h : a.toNat % 8 = 0)
    (size : a.toNat + 8 ≤ 0x2000000) : DataAccess permissions.readable a 8 :=
  ⟨h, readable (size.trans (by decide))⟩

variable {tx : Tx} {coins : List Coin} {i n : Nat} {input : TxIn} {coin : Coin} {m : Memory}

/-- An installed caller with an active P2SH output and a non-push-only
scriptSig returns the error for the push-only test. -/
theorem reject (flags : Script.Flags)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (sigOk : input.scriptSig.code.val.length ≤ 10000)
    (enabled : flags.p2sh = true)
    (hash : Script.isPayToScriptHash coin.output.scriptPubKey.code.val = true)
    (bad : Script.isPushOnly input.scriptSig.code.val = false)
    (caller : WitnessCaller m i tx.body.inputs.val.length n input.scriptSig.code.val
      coin.output.scriptPubKey.code.val images) :
    RejectedPush permissions live reply old m
      (registers flags i coin.output.scriptPubKey.code.val) 0xc000
      (word input.scriptSig.code.val.length) input.scriptSig.code.val
      (Script.scriptCheck flags coins i tx) := by
  have valid := List.getElem?_eq_some_iff.mp selected |>.choose
  have pkOk : coin.output.scriptPubKey.code.val.length ≤ 10000 := by
    simp only [Script.isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at hash
    rw [hash.1.1.1]
    decide
  have base := original valid fit sigOk pkOk caller
  obtain ⟨env, _, parser, helpers⟩ := prepared (Malformed.original valid fit sigOk pkOk base).1
  let r := registers flags i coin.output.scriptPubKey.code.val
  let e := SplitFixture.entryIn valid fit caller.1 entryRead
  have a := pushInput caller sigOk parser stackClear
  have b := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.lockingIn caller.1) (parses_of_scriptHash hash) pkOk
  have flag := (btcdFlagArgument_p2sh flags).1.mpr enabled
  have err := pushErrorImage sigOk (Malformed.errorImage base) helpers
  exact returns_notPushOnly (r := r) order selected spent enabled env e
    (btcdFlagArgument_clean flags).1 (btcdFlagArgument_pushOnly flags).1 flag
    rfl (by decide : (0x5000 : Word) &&& ~~~1 = 0x5000)
    allocation stackClear parser (pushImage caller) a b rfl hash bad err responses

end BtcLean.Impl.ISA.RV64.EngineWitness.Candidate
