import BtcLean.Impl.ISA.RV64.CoreEverySpendHashed
import BtcLean.Impl.ISA.RV64.ModelImplemented
import BtcLean.Impl.ISA.Spend.SpendInRange
import BtcLean.Impl.ISA.X86.EverySpendLoaded
import BtcLean.Impl.ISA.X86.ModelEngineAgrees
import BtcLean.Impl.ISA.X86.ModelImplemented

/-!
  # All four binaries give the same verdict on every spend

  This file puts the four general theorems side by side: btcd on RV64 and on x86-64, and
  Bitcoin Core on RV64 and on x86-64. All four take the same transaction, the same spent coins
  and the same consensus flags.

  Checked claims:
  * `agree_every_four`: each binary has a concrete memory that holds its linked code and the
    spend. There the two calls of btcd, NewEngine and Execute, accept exactly if the Script rule
    `scriptCheck` accepts, and VerifyScript of Core returns the same judgment. No condition on a
    machine state remains.
  * `judge_every_four`: this holds for every input of every transaction in a block. The only bound
    on a script is the one that the nodes check before a coin enters their set: a spent script has
    at most 10,000 bytes.
  * `accept_every_four`: if the Script rule accepts every input of a transaction in a block, then
    all four binaries accept each of them. No condition on the size of a script or of a witness
    remains.

  The Go runtime, the storage functions of Core and secp256k1 are concrete libraries that follow
  their contracts. Their own machine code is not run. The hash functions of btcd on both processors
  and of Core on RV64 are the linked ones. Core on x86-64 takes them from such a library.
  `SpendInRange` lists the bounds on the spend.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Core.CacheLoader (seat)
open BtcLean.Impl.ISA.Core.SecpParse (pointBytes pairBytes)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext scriptCheck)
open BtcLean.Serialize

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin}

/-- btcd on RV64 runs NewEngine and Execute on the spend and gives the verdict `ok`. The caller
gets control back at `link`. The hash functions are the linked code. -/
def BtcdRV64 (flags : Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn)
    (coin : Coin) (link : Word) (ok : Bool) : Prop :=
  let ctx : SpendContext := ⟨coins.map Coin.output, i, tx⟩
  let scene := RV64.Model.spending tx i input coin coins
  RV64.NewEngine.Implements RV64.Model.permissions
    (RV64.Runtime.runtime RV64.Model.permissions RV64.Model.arena) RV64.Model.respond
    [RV64.Runtime.fetchBase] (RV64.Model.fetching scene flags ctx.amount.toBitVec link)
    scene.whole RV64.Model.root ok

/-- btcd on x86-64 runs NewEngine and Execute on the spend and gives the verdict `ok`. The hash
functions are the linked code. -/
def BtcdX86 (flags : Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn)
    (coin : Coin) (f : X86.Flags) (ok : Bool) : Prop :=
  let ctx : SpendContext := ⟨coins.map Coin.output, i, tx⟩
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  X86.NewEngine.Implements X86.Model.permissions X86.Model.runtime
    X86.Model.Relied X86.Model.Fixed (X86.OpCheckSig.Lasting X86.Model.Relied X86.Model.old)
    X86.Model.respond
    (X86.Model.placed tx.body i input sig pk (tx.inputWitness i)
      (.one (coins.map Coin.output, coin.output.value.toBitVec)))
    (X86.Model.asking flags i pk ctx.amount.toBitVec) f X86.Model.old X86.Model.tls 0x400000
    (X86.Model.place sig) (word sig.length) sig ok

/-- Core's VerifyScript on RV64 returns the judgment of the Script rule on the spend, and the
status word has the code of the reference error. The hash functions are the linked code. -/
def CoreRV64 (flags : Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn)
    (coin : Coin) : Prop :=
  ∃ (H : _) (F : Flight H) (lib : _),
    RV64.CoreScriptHash.Assumed RV64.CoreScriptHash.Loaded.permissions H F lib pointBytes pairBytes
      seat none ∧
    RV64.Wide.Leads RV64.CoreScriptHash.Loaded.permissions lib
      (RV64.CoreScriptHash.Loaded.tapCaller flags coins i tx input coin)
      (RV64.CoreScriptHash.Loaded.Judged flags coins i tx input coin)

/-- Core's VerifyScript on x86-64 does the same. -/
def CoreX86 (flags : Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn)
    (coin : Coin) (f : X86.Flags) : Prop :=
  ∃ (H : _) (F : Flight H) (lib : _),
    lib.Covers (X86.throwLibrary H F) ∧
    X86.ScriptHash.Outside X86.Verify.SequencePool.permissions H lib pointBytes
      pairBytes ∧
    lib.Covers (X86.XOnly.library X86.Verify.SequencePool.permissions pointBytes) ∧
    X86.Served X86.Verify.SequencePool.permissions lib
      (X86.ScriptHash.Loaded.Judged flags coins i tx input coin)
      (X86.ScriptHash.Loaded.tapCaller flags f coins i tx input coin)

/-- For every spend in range all four binaries give the verdict of the Script rule. -/
theorem agree_every_four (h : SpendInRange coins i tx input coin)
    (paired : flags.witness = true → flags.p2sh = true) {link : Word}
    (even : link &&& ~~~1 = link) (f g : X86.Flags) :
    BtcdRV64 flags coins i tx input coin link (scriptCheck flags coins i tx) ∧
      BtcdX86 flags coins i tx input coin f (scriptCheck flags coins i tx) ∧
      CoreRV64 flags coins i tx input coin ∧ CoreX86 flags coins i tx input coin g := by
  refine ⟨?_, ?_,
    RV64.CoreScriptHash.Loaded.exists_hashed h.loaded h.outputs paired,
    X86.ScriptHash.Loaded.exists_every h.loaded h.outputs paired⟩
  · unfold BtcdRV64 RV64.Model.Scene.whole
    dsimp only
    split
    · rename_i short
      exact RV64.Model.hashing_code true h.limits h.selected h.spent h.ordered short h.locking
        h.fits (nomatch ·) paired even
    · rename_i long
      exact RV64.Model.distant_code (c := RV64.Model.spending tx i input coin coins) h.limits
        h.selected h.locking h.fits even rfl h.ordered h.spent rfl (Nat.lt_of_not_le long)
  · unfold BtcdX86
    dsimp only
    refine X86.NewEngine.Agrees.placed h.limits h.selected rfl h.locking h.fits ?_
    unfold X86.Model.placed X86.Model.place
    split
    · rename_i short
      exact X86.Model.engine_agrees_example h.limits h.ordered h.selected h.spent rfl rfl short
        h.locking paired h.fits nofun fun _ _ _ _ => rfl
    · rename_i long
      exact X86.Model.engine_refuses_far h.limits h.ordered h.selected h.spent rfl rfl
        (Nat.lt_of_not_le long) h.locking h.fits

/-- All four binaries give the verdict of the Script rule on every input of every transaction in a
block. The premises are the weight limit of the block, one coin for each input, spent scripts of
at most 10,000 bytes, and an amount that is not negative. No node keeps a coin with a longer
script. -/
theorem judge_every_four {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63)
    (each : ∀ c ∈ coins, c.output.scriptPubKey.code.val.length ≤ 10000)
    (paired : flags.witness = true → flags.p2sh = true) {link : Word}
    (even : link &&& ~~~1 = link) (f g : X86.Flags) :
    BtcdRV64 flags coins i tx input coin link (scriptCheck flags coins i tx) ∧
      BtcdX86 flags coins i tx input coin f (scriptCheck flags coins i tx) ∧
      CoreRV64 flags coins i tx input coin ∧ CoreX86 flags coins i tx input coin g :=
  agree_every_four (.of_weight weight member ordered selected spent amount each) paired even f g

/-- All four binaries accept every input of every transaction in a block that the Script check
accepts. The premises are consensus rules: the weight limit of the block, one coin for each input,
a valid spend for each input, and an amount that is not negative. The size of a script, of the
witness or of a tapscript has no other limit. -/
theorem accept_every_four {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63)
    (valid : ∀ k < tx.body.inputs.val.length, scriptCheck flags coins k tx = true)
    (paired : flags.witness = true → flags.p2sh = true) {link : Word}
    (even : link &&& ~~~1 = link) (f g : X86.Flags) :
    BtcdRV64 flags coins i tx input coin link true ∧ BtcdX86 flags coins i tx input coin f true ∧
      CoreRV64 flags coins i tx input coin ∧ CoreX86 flags coins i tx input coin g := by
  have h := agree_every_four (.of_valid weight member ordered selected spent amount valid) paired
    even f g
  rwa [valid i (List.getElem?_eq_some_iff.mp selected).choose] at h

end BtcLean.Impl.ISA.Spend
