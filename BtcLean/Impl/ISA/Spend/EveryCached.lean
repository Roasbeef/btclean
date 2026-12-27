import BtcLean.Impl.ISA.RV64.CoreEverySpendLinkedHashed
import BtcLean.Impl.ISA.Spend.EveryCaller
import BtcLean.Impl.ISA.X86.EverySpendLinkedLoaded

/-!
  # All four binaries as their block validation calls them

  Both programs keep a signature cache. Core's block validation checks signatures with a checker
  that looks into this cache first. The code of the cache runs here too: the lookup, the storing of
  new entries, the moves of old ones and the ageing. The table can have any entries that come from
  valid signatures.

  Checked claims:
  * `judge_every_cached`: for every input of a transaction in a block, all four binaries give the
    verdict of the Script rule in the way in which their block validation calls them. Afterwards
    each entry in Core's table still comes from a valid signature.
  * `exists_table`: each cache has such a table, for example an empty one.

  The verdict of Core has one premise about SHA-256. An input that this run asks the cache about
  has neither the digest zero nor the digest of another such input or of a logged one. Without a
  cache there is no such premise, see `EveryFour`.

  Limits: the caller of btcd passes a signature cache on RV64. On x86-64 it passes nil here. On RV64
  the hash functions of both programs are the linked code. On x86-64 they are contracts.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core (LoadedCache)
open BtcLean.Impl.ISA.Core.CacheLoader (seat)
open BtcLean.Impl.ISA.Core.CacheTableLoader (table exists_cells)
open BtcLean.Impl.ISA.Core.SecpParse (pointBytes pairBytes)
open BtcLean.Script (scriptCheck)
open BtcLean.Script.SignatureCache (Confused)
open BtcLean.Serialize

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin}

open RV64 RV64.CoreScriptHash RV64.CoreScriptHash.Loaded in
/-- Core's VerifyScript on RV64 runs with the checker that has the signature cache `one`. The bytes
`cells` are the table of the cache, and `log` lists the inputs of the entries that it holds. The
call returns the judgment of the Script rule, and the table stays honest. The cache and the hash
functions are the linked code. -/
def CachedRV64 (one : LoadedCache) (cells : Memory) (log : List (List UInt8))
    (flags : Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin) :
    Prop :=
  let start := linkedCaller one cells flags coins i tx input coin
  ∃ (H : _) (F : Flight H) (outer base : RV64.Library),
    Assumed permissions H F outer pointBytes pairBytes seat none ∧
    CacheAssumed tablePermissions table imports base ∧
    Behind permissions table.regions (loadedCaller (some one) flags coins i tx input coin).mem
      outer base ∧
    ((∀ t input', Visits (Wide.Step tablePermissions) base start t →
      CoreSpend.asked one.cache t = some input' →
        ¬Confused (Passed tablePermissions base one.cache log start) input') →
      Wide.Leads tablePermissions base start fun v => Judged flags coins i tx input coin v ∧
        table.Fields v.mem ∧ table.Sound (one.cache.Stores
          (Passed tablePermissions base one.cache log start)) v.mem)

open X86 X86.ScriptHash X86.ScriptHash.Loaded X86.Verify.SequencePool in
/-- Core's VerifyScript on x86-64 does the same. Here the hash functions are contracts. -/
def CachedX86 (one : LoadedCache) (cells : Memory) (log : List (List UInt8))
    (flags : Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin)
    (f : X86.Flags) : Prop :=
  let start := linkedCaller one cells flags f coins i tx input coin
  ∃ (H : _) (F : Flight H) (outer low : X86.Library),
    outer.Covers (throwLibrary H F) ∧ ScriptHash.Outside permissions H outer pointBytes pairBytes ∧
    outer.Covers (X86.XOnly.library permissions pointBytes) ∧
    X86.Behind permissions table.regions (loadedCaller (some one) flags f coins i tx input coin).mem
      outer low ∧ X86.CacheTables.Serves low tablePermissions table ∧
    ((∀ t input', Visits (X86.CheckedStep tablePermissions) low start t →
      CheckSig.asked one.cache t = some input' →
        ¬Confused (CheckSig.Reached tablePermissions low one.cache log start) input') →
      X86.Served tablePermissions low (fun v => Judged flags coins i tx input coin v ∧
        table.Fields v.mem ∧ table.Sound (one.cache.Stores
          (CheckSig.Reached tablePermissions low one.cache log start)) v.mem) start)

/-- For every cache there is a table that holds no wrong entry. -/
theorem exists_table (one : LoadedCache) :
    ∃ cells, table.Fields cells ∧ table.Sound (one.cache.Stores (· ∈ [])) cells :=
  exists_cells one.cache (· ∈ [])

/-- All four binaries give the verdict of the Script rule on every input of every transaction in a
block, in the way in which their block validation calls them. btcd gets the signature hashes of a
transaction with witness data and computes the others. Core looks into its signature cache and
stores new entries if its caller asks for it. The premises are consensus rules on the block, spent
scripts of at most 10,000 bytes, and a table with entries from valid signatures. -/
theorem judge_every_cached {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (apart : (tx.body.inputs.val.map TxIn.prevout).Nodup)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63)
    (each : ∀ c ∈ coins, c.output.scriptPubKey.code.val.length ≤ 10000)
    (paired : flags.witness = true → flags.p2sh = true) {link : Word}
    (even : link &&& ~~~1 = link) (f g : X86.Flags) (one : LoadedCache) {cells : Memory}
    {log : List (List UInt8)} (fields : table.Fields cells)
    (honest : table.Sound (one.cache.Stores (· ∈ log)) cells) :
    ValidatedRV64 (cached flags tx) flags coins i tx input coin link
        (scriptCheck flags coins i tx) ∧
      ValidatedX86 (cached flags tx) flags coins i tx input coin f
        (scriptCheck flags coins i tx) ∧
      CachedRV64 one cells log flags coins i tx input coin ∧
      CachedX86 one cells log flags coins i tx input coin g := by
  have range := SpendInRange.of_weight weight member ordered selected spent amount each
  have btcd := validated range apart paired even f
  exact ⟨btcd.1, btcd.2,
    RV64.CoreScriptHash.Loaded.exists_linked_hashed one range.loaded range.outputs paired fields
      honest,
    X86.ScriptHash.Loaded.exists_every_linked one range.loaded range.outputs paired fields honest⟩

end BtcLean.Impl.ISA.Spend
