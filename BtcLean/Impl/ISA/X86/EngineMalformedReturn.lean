import BtcLean.Impl.ISA.X86.EngineMalformedInput
import BtcLean.Impl.ISA.X86.EngineWitnessBothUnexpected
import BtcLean.Impl.ISA.Spend.MalformedFlags

/-!
  # The x86-64 constructor rejects malformed unlocking bytes

  The parser runs after the first two allocations and before the
  witness check. Both the failing opcode and its message come from
  the selected caller. No execution of the scripts is required.

  Checked claims:
  * For an installed caller with both scripts within the size limit
    and locking length other than 23, failure to parse scriptSig
    returns a nil engine and a boxed error agreeing with scriptCheck.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Malformed

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Spend Spend.Malformed NewEngine WithWitness
open Tokenizer (word)
open RV64.EngineWitness (old live)

set_option maxRecDepth 65536

private theorem entryRead (a : Word) (_h : a.toNat % 8 = 0)
    (size : a.toNat + 8 ≤ 0x2000000) : UserSpan permissions.readable a 8 :=
  readable (size.trans (by decide))

variable {tx : Tx} {coins : List Coin} {i n : Nat} {input : TxIn} {coin : Coin} {m : Memory}

/-- With a malformed scriptSig and a locking length other than 23,
the constructor returns the error for the failed push before checking
the witness. The two error helpers use the concrete caller memory. -/
theorem reject (flags : Script.Flags)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (bad : ¬Parses input.scriptSig.code.val)
    (sigOk : input.scriptSig.code.val.length ≤ 10000)
    (pkOk : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (plain : word coin.output.scriptPubKey.code.val.length ≠ 23)
    (caller : WitnessCaller m i tx.body.inputs.val.length n input.scriptSig.code.val
      coin.output.scriptPubKey.code.val images) :
    RejectedParse permissions live protect reply old 0
      (registers flags i coin.output.scriptPubKey.code.val) .unknown m 0xc000
      input.scriptSig.code.val
      (Script.scriptCheck flags coins i tx) := by
  have valid := List.getElem?_eq_some_iff.mp selected |>.choose
  obtain ⟨env, _, parser, _⟩ := prepared (original valid fit sigOk pkOk caller).1
  let r := registers flags i coin.output.scriptPubKey.code.val
  let e := SplitFixture.entryIn valid fit caller.1 entryRead
  have first := invalid (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn caller.1) bad sigOk
  have guard : readLE m (r 14 + 16) 8 = 0x7000 := caller.1.readField (i := 6) rfl
  have link : readLE m (r 4) 8 = 0x5000 := caller.1.readField (i := 7) rfl
  exact returns_malformed_sig (r := r) order selected spent env e rfl plain
    (btcdFlagArgument_clean flags).2 (btcdFlagArgument_pushOnly flags).2 rfl rfl rfl
    first.access.guard (by rw [guard]; decide) (by rw [link]; decide)
    allocations parser (errorImage caller) responses first sigOk

end BtcLean.Impl.ISA.X86.EngineWitness.Malformed
