import BtcLean.Impl.ISA.X86.EngineCandidateRuntime
import BtcLean.Impl.ISA.X86.EngineWitnessPushSetup
import BtcLean.Impl.ISA.Spend.CandidateFlags
import BtcLean.Impl.ISA.Spend.CandidateParse

/-!
  # Active P2SH rejection in the x86-64 constructor

  With a matching scriptPubKey the linked code tests scriptSig for
  push-only form before parsing either script. The caller supplies the
  actual locking bytes and the scanner has a concrete allocation and
  error responder even when a token is incomplete.

  Checked claims:
  * The constructor returns a nil engine and a boxed error when
    P2SH is active, the template matches and scriptSig is not push-only.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Candidate

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Spend NewEngine WithWitness
open Tokenizer (word)
open RV64.EngineWitness (old live)

set_option maxRecDepth 65536

private theorem entryRead (a : Word) (_h : a.toNat % 8 = 0)
    (size : a.toNat + 8 ≤ 0x2000000) : UserSpan permissions.readable a 8 :=
  readable (size.trans (by decide))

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
    RejectedPush permissions live reply old 0 m
      (registers flags i coin.output.scriptPubKey.code.val) .unknown 0xc000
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
  have a := pushInput caller sigOk parser Push.free
  have b := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.lockingIn caller.1) (parses_of_scriptHash hash) pkOk
  have flag := (btcdFlagArgument_p2sh flags).2.trans enabled
  have err := pushErrorImage (Malformed.errorImage base) helpers
  have link : readLE m (r 4) 8 = 0x5000 := caller.1.readField (i := 7) rfl
  exact returns_notPushOnly (r := r) order selected spent enabled env e
    (btcdFlagArgument_clean flags).2 (btcdFlagArgument_pushOnly flags).2 flag
    rfl rfl rfl (by rw [link]; decide)
    allocation Push.free parser (pushImage caller) a b rfl hash bad err responses

end BtcLean.Impl.ISA.X86.EngineWitness.Candidate
