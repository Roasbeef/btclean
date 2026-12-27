import BtcLean.Impl.ISA.X86.EngineAgrees
import BtcLean.Impl.ISA.X86.SigCacheTapHeld
import BtcLean.Impl.ISA.X86.SigCacheWitness

/-!
  # btcd agrees with the Script check on x86-64 with its own signature cache

  `EngineCaller.agreesBy` holds for every family of caches for which the ECDSA
  check and the BIP340 check meet their contracts. btcd's engine holds a cache
  that is nil, or whose Exists finds only checks that pass and whose Add
  returns. This module gives the headline for such a cache. For the ECDSA
  checks the family is `HeldWith`. For a Taproot output the premise
  `TaprootGivenWith` asks for the BIP340 contract, and `TapCache.heldAt` gives it
  for the same cache when the budget of a Schnorr call leaves room for the
  two calls of the cache.

  Checked claims:
  * A cache that finds only checks that pass meets the BIP340 contract with the
    stack and the heap of the Taproot supplies, if these cover the cache.
  * For every spend, btcd accepts it if and only if the full Script check does,
    also when the caller passes such a cache.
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
  {dc feeC d checkFee e callS : Nat}

/-- The cache at `sc` meets the BIP340 contract in the shape of the Taproot premises: for the stack
`fee.stack` of a library call and the price `call` of a Schnorr check, if the Schnorr calls cost
at most what is left of `call` after the two calls of the cache, and the stack covers them. -/
theorem _root_.BtcLean.Impl.ISA.X86.SigCache.TapCache.heldAt {most call : Nat}
    (calls : SchnorrCalls p lib H e most callS) (copies : Copies p lib H)
    (cache : CacheGiven p lib H dc feeC I m sc)
    (move : sc ≠ 0 → Linked p I m (btcdAMD64MemmoveBase, btcdAMD64Memmove))
    (price : call = feeC + callS + feeC) (deep : 264 + dc + e ≤ fee.stack + 128) :
    SigCache.TapCache p lib H (fee.stack + 128) most call I m sc :=
  price ▸ (SigCache.TapCache.held calls copies cache move).deeper deep

/-- For two good scripts, btcd accepts a spend if and only if the full Script check does, when the
caller passes btcd's signature cache `sc`: nil, or linked code whose Exists finds only checks that
pass and whose Add returns. The ECDSA check below the cache uses `d` bytes of stack and
`checkFee` bytes of heap. For a Taproot output the premise `tap` also asks for the BIP340
contract, which `TapCache.heldAt` gives. -/
theorem EngineCaller.agreesHeld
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
    (stack : fee.stack = 136 + dc + d) (price : fee.check = feeC + checkFee + feeC)
    (verifies : ∀ K heap, Ecdsa.Verifies p lib H d checkFee K heap)
    (cache : CacheGiven p lib H dc feeC I m sc) :
    Agrees p lib live protect I respond m r f old fs ra at_.script at_.cap sig
      (scriptCheck flags coins i tx) :=
  h.agreesBy (C := HeldWith p lib H dc feeC) g more errors services w hashes tap copy long rich
    ordered selected spent left right (HeldWith.held g.image cache)
    (HeldWith.checks g.runtime stack price verifies)

end BtcLean.Impl.ISA.X86.NewEngine
