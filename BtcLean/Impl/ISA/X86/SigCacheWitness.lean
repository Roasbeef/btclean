import BtcLean.Impl.ISA.X86.EngineNestedVerdict
import BtcLean.Impl.ISA.X86.SigCacheBare

/-!
  # Version-zero witness spends on x86-64 with btcd's signature cache

  `native_spends` and `nested_spends` hold for any family of caches for which
  CheckSignature meets its contract. This module gives them for the caches that
  btcd's engine can hold, with the conditions of `EngineCaller.spendsHeld`.

  Checked claims:
  * For every spend of a version-zero witness program, native or inside P2SH,
    NewEngine returns an engine and Execute agrees with the full Script check,
    also when the caller passes a signature cache whose Exists finds only checks
    that pass and whose Add returns.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Fees nestedBudget)
open BtcLean.Script
open BtcLean.Serialize

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {H : GoHeap} {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra wit : Word}
  {i count room : Nat} {sig pk redeem program : List UInt8} {flags : Script.Flags}
  {lib : Library} {fee : Fees} {base F need spare c : Nat} {items : List Item}
  {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {sc : Word}
  {dc feeC d checkFee : Nat}

/-- The cache of the caller: nil, or linked code whose Exists finds only checks that pass and
whose Add returns, for all inputs and memories that keep the inputs `I` and their bytes. -/
abbrev CacheGiven (p : Permissions) (lib : Library) (H : GoHeap) (dc feeC : Nat)
    (I : Word → Prop) (m : Memory) (sc : Word) : Prop :=
  sc ≠ 0 →
    Linked p I m (btcdAMD64SigCacheCheckBase, btcdAMD64SigCacheCheck) ∧
    Linked p I m (btcdAMD64SigCacheExistsBase, btcdAMD64SigCacheExists) ∧
    Linked p I m (btcdAMD64SigCacheAddBase, btcdAMD64SigCacheAdd) ∧
    ∀ K heap, (∀ x, I x → K x) → (∀ x, I x → heap x = m x) →
      SigCache.Finds p lib H dc feeC K heap sc ∧ SigCache.Adds p lib H dc feeC K heap sc

/-- For every spend of an output with a version-zero witness program and an empty input script,
NewEngine returns an engine, and Execute agrees with the full Script check. The caller passes the
signature cache `sc`, with the conditions of `spendsHeld`. -/
theorem EngineCaller.native_spendsHeld
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (sig := [])
      (pk := pk) at_ flags ⟨coins.map Coin.output, i, tx⟩ sc)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (hashes : HashArguments p I m r ⟨coins.map Coin.output, i, tx⟩ 0)
    (arguments : FetchArguments m r old) (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongWitness p lib H fee.stack items.length c)
    (rich : 10000 * F + 4 * H.charge 24 + WitnessStart.startCost H (2 * F) c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = []) (right : coin.output.scriptPubKey.code.val = pk)
    (found : witnessProgram? pk = some (0, program)) (active : flags.witness = true)
    (present : r 0 ≠ 0)
    (stack : fee.stack = 136 + dc + d) (price : fee.check = feeC + checkFee + feeC)
    (verifies : ∀ K heap, Ecdsa.Verifies p lib H d checkFee K heap)
    (cache : CacheGiven p lib H dc feeC I m sc) :
    ∃ vm pair main alt s, Built false p live respond old fs vm pair main alt r f m at_.script
        (word ([] : List UInt8).length) at_.cap s (some (nativeWords r 0 program.length)) ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) :=
  h.native_spends (C := HeldWith p lib H dc feeC) g more w hashes arguments copy long rich ordered
    selected spent left right found active present (HeldWith.held g.image cache)
    (HeldWith.checks g.runtime stack price verifies)

/-- For every spend of a P2SH output with a version-zero witness program as its redeem script,
NewEngine returns an engine, and Execute agrees with the full Script check. The caller passes the
signature cache `sc`, with the conditions of `spendsHeld`. -/
theorem EngineCaller.nested_spendsHeld
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ sc)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (hashes : HashArguments p I m r ⟨coins.map Coin.output, i, tx⟩ 0)
    (code : PushCode p live m old) (deep : RedeemStack p live respond m r f old fs)
    (arguments : FetchArguments m r old)
    (answers : PushRuntime p live respond old fs r f m (at_.script + 1) redeem.length)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongWitness p lib H fee.stack items.length c)
    (rich : nestedBudget H F c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (0, program)) (active : flags.witness = true)
    (wide : 7 ≤ redeem.length ∨ Execute.Blocks p)
    (stack : fee.stack = 136 + dc + d) (price : fee.check = feeC + checkFee + feeC)
    (verifies : ∀ K heap, Ecdsa.Verifies p lib H d checkFee K heap)
    (cache : CacheGiven p lib H dc feeC I m sc) :
    ∃ vm pair main alt s cap, Built true p live respond old fs vm pair main alt r f m at_.script
        (word sig.length) at_.cap s (some (nestedWords at_.script cap 0 program.length)) ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) :=
  h.nested_spends (C := HeldWith p lib H dc feeC) g more w hashes code deep arguments answers copy
    long rich ordered selected spent left right only lock found active wide
    (HeldWith.held g.image cache) (HeldWith.checks g.runtime stack price verifies)

end BtcLean.Impl.ISA.X86.NewEngine
