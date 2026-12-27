import BtcLean.Impl.ISA.X86.SigCacheAgrees
import BtcLean.Impl.ISA.X86.SigCacheMeets

/-!
  # btcd agrees with the Script check on x86-64 with a cache from NewSigCache

  `EngineCaller.agreesHeld` asks the caller for a cache whose Exists finds only
  checks that pass and whose Add returns. A cache from NewSigCache is one:
  Exists and Add run from their linked code, and only the lock, the map, the
  comparison of bytes and the atomic addition of the Go runtime remain as
  contracts.

  Checked claims:
  * For every spend, btcd accepts it if and only if the full Script check does,
    also when the caller passes a cache from NewSigCache.
  * The two scripts can be any scripts: the caller gives the facts about Execute
    and about the witness only for good scripts.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (Blocks invoke)
open BtcLean.Impl.ISA.X86.Loop (Fees)
open BtcLean.Script
open BtcLean.Serialize

variable {p : Permissions} {live protect I : Word → Prop} {respond : State → Option State}
  {H : GoHeap} {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra wit : Word}
  {i room : Nat} {sig pk : List UInt8} {flags : Script.Flags} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin} {lib : Library} {fee : Fees} {base F need spare c : Nat}
  {items : List Item} {sc : Word}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length
    sig.length}
  {dc feeC d checkFee : Nat}

/-- For two good scripts, btcd accepts a spend if and only if the full Script check does, when the
caller passes btcd's signature cache `sc`: nil, or a cache from NewSigCache whose runtime functions
need `dc` bytes of stack and take at most `feeC` from the heap each. The ECDSA check below the
cache uses `d` bytes of stack and `checkFee` bytes of heap. For a Taproot output the premise `tap`
also asks for the BIP340 contract, which `TapCache.heldAt` gives. -/
theorem EngineCaller.agreesMade
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ sc)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (errors : ScriptErrors p live protect respond m r f old fs at_.script at_.cap sig)
    (services : SpendServices p live respond m r f old fs pk)
    (w : flags.witness = true →
      WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (hashes : flags.witness = true → ∀ ver, Finds sig pk ver →
      Hashing p lib live I respond H a (10000 * F + spare) m r f old fs
        (flags.p2sh && isPayToScriptHash pk) at_.script (word sig.length) at_.cap
        ⟨coins.map Coin.output, i, tx⟩ ver)
    (tap : ∀ key, flags.witness = true ∧ flags.taproot = true → sig = [] → key.length = 32 →
      pk = Spend.versionOneScript key →
        TaprootGivenWith p lib live I respond H a fee (10000 * F + spare) m r f old fs at_.script
          at_.cap ⟨coins.map Coin.output, i, tx⟩ items key base F need spare sc)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongWitness p lib H fee.stack items.length c)
    (rich : Loop.nestedBudget H F c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (stack : fee.stack = 136 + (280 + dc) + d)
    (price : fee.check = 6 * feeC + checkFee + 6 * feeC)
    (verifies : ∀ K heap, Ecdsa.Verifies p lib H d checkFee K heap)
    (made : sc ≠ 0 → ∃ M, SigCache.Made p lib H dc feeC I m sc M) :
    Agrees p lib live protect I respond m r f old fs ra at_.script at_.cap sig
      (scriptCheck flags coins i tx) :=
  h.agreesHeld g more errors services w hashes tap copy long rich ordered selected spent left right
    stack price verifies (SigCache.Made.given made)

/-- btcd accepts a spend if and only if the full Script check does, when the caller passes a
cache from NewSigCache or none. The two scripts can be any scripts, and a witness program can have
any version. The caller gives the facts about Execute and about the witness only for good scripts,
because btcd looks at nothing else in the other cases. -/
theorem ScriptCaller.agreesMade
    (e : ScriptCaller p live respond m r f old fs (pk := pk) at_ flags)
    (errors : ScriptErrors p live protect respond m r f old fs at_.script at_.cap sig)
    (h : Good sig → Good pk →
      EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
        ⟨coins.map Coin.output, i, tx⟩ sc ∧ SpendServices p live respond m r f old fs pk ∧
      (flags.witness = true →
        WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room) ∧
      (flags.witness = true → ∀ ver, Finds sig pk ver →
        Hashing p lib live I respond H a (10000 * F + spare) m r f old fs
          (flags.p2sh && isPayToScriptHash pk) at_.script (word sig.length) at_.cap
          ⟨coins.map Coin.output, i, tx⟩ ver) ∧
      ∀ key, flags.witness = true ∧ flags.taproot = true → sig = [] → key.length = 32 →
        pk = Spend.versionOneScript key →
          TaprootGivenWith p lib live I respond H a fee (10000 * F + spare) m r f old fs at_.script
            at_.cap ⟨coins.map Coin.output, i, tx⟩ items key base F need spare sc)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongWitness p lib H fee.stack items.length c)
    (rich : Loop.nestedBudget H F c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (stack : fee.stack = 136 + (280 + dc) + d)
    (price : fee.check = 6 * feeC + checkFee + 6 * feeC)
    (verifies : ∀ K heap, Ecdsa.Verifies p lib H d checkFee K heap)
    (made : sc ≠ 0 → ∃ M, SigCache.Made p lib H dc feeC I m sc M) :
    Agrees p lib live protect I respond m r f old fs ra at_.script at_.cap sig
      (scriptCheck flags coins i tx) := by
  by_cases good : Good sig ∧ Good pk
  · obtain ⟨caller, services, w, hashes, tap⟩ := h good.1 good.2
    exact caller.agreesMade g more errors services w hashes tap copy long rich ordered selected
      spent left right stack price verifies made
  subst left right
  rcases e.refuses errors ordered selected spent good with refused | refused
  · exact .inr (.inr (.inl refused))
  · exact .inr (.inr (.inr (.inr (.inl refused))))

end BtcLean.Impl.ISA.X86.NewEngine
