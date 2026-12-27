import BtcLean.Impl.ISA.RV64.EngineAgrees

/-!
  # btcd and the Script rule agree on every spend on RV64

  `EngineCaller.decides` has three outcomes, and each one names its requests to the Go
  runtime. This file joins them into one statement about the caller of btcd.

  Checked claims: for all pairs of scripts that parse and that are not both empty, for every
  witness and for all consensus flags, a caller that runs NewEngine and then Execute sees
  two nil errors exactly if the Script rule accepts the spend. This covers P2PK, P2PKH, bare
  multisig, P2SH, P2WPKH, P2WSH, both of these inside P2SH, the Taproot key path, tapscripts
  and witness programs of later versions.

  The spends with two empty scripts, with a script that does not parse and with a script of
  more than 10,000 bytes have their own theorems, because the caller gives other facts there.
  The caller passes the cached hashes of the transaction if a witness program runs.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

variable {p : Permissions} {live protect I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {space i need fee spare depth cost inner e sum deep big below call most room : Nat}
  {m : Memory} {r : Nat → Word} {old wit n rows row method out : Word} {sig pk : List UInt8}
  {lib : Library} {flags : Script.Flags} {items : List Item} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin} {code : List Word}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length
    sig.length}

/-- btcd accepts a spend with complete scripts if and only if the full Script check does.
`code` lists the methods of the caller that NewEngine can call, and `leads` says that the
answers that the premises allow are runs. -/
theorem EngineCaller.agrees
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (T : EngineTools p live protect respond rest m r old at_.script at_.cap sig)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e sum
      inner need deep big)
    (many : ¬Taproots flags pk → 1001 < items.length → ∃ d rate,
      LongSupplies p lib H need d rate items.length ∧
        witnessBudget H fee big + longBudget fee rate items.length ≤ spare)
    (C : HashCaller p I m r flags sig pk tx.body)
    (stack : need + 256 ≤ a.depth) (rich : witnessBudget H fee big + 3 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (some' : sig = [] → pk ≠ [])
    (F : Supplied p live respond rest old m r n rows row method out)
    (tap : Taproots flags pk → r 9 ≠ 0 ∧ TaprootCaller p lib live I respond H a
      (10000 * fee + spare) m r old at_.script (word sig.length) at_.cap n row method
        out ⟨coins.map Coin.output, i, tx⟩ items cost inner fee need big spare below call most
        room ∧ (1000 < items.length → ∃ d rate, LongSupplies p lib H need d rate items.length ∧
          taprootBudget H fee call room big (items.map Item.bytes).reverse +
            3 * items.length * rate ≤ spare))
    (leads : ∀ s t, rest s t → Leads p respond code s t) :
    Agrees p lib respond code r m old (scriptCheck flags coins i tx) := by
  rcases h.decides T G A many C stack rich ordered selected spent left right some' F tap with
    ⟨_, out⟩ | out | out
  · exact out.agrees
  · exact out.agrees
  · exact out.agrees leads

end BtcLean.Impl.ISA.RV64.NewEngine
