import BtcLean.Impl.ISA.BlockImages.BtcdSanityRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinAddAll
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCoins
import BtcLean.Impl.ISA.RV64.Chain.Go.ErrorLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.HashLibrary

/-!
  # What btcd's functions for the coins of a block rely on

  The functions that connect the transactions of a block call each other. All of them need the
  same parts of the runtime, the same constants and the same code.

  Checked claims:
  * `CoinCode.frozen`: the code stays.
  * `leads_callAddAll`: a call of `AddTxOuts` for one transaction of a block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The functions of the runtime and of other packages. -/
structure CoinRuntime (G : Program) (V : CoinMapView) : Prop where
  /-- The runtime. -/
  rt : Runtime G
  /-- The tokenizer of the scripts. -/
  tokens : TokenLibrary G
  /-- Functions for blocks. -/
  blocks : BlockLibrary G
  /-- Functions for messages. -/
  msg : MessageLibrary G
  /-- The hash of a block header. -/
  hashes : HashLibrary G
  /-- The maps from outpoints to coins. -/
  maps : CoinMapLibrary G V
  /-- The messages of the errors. -/
  errors : ErrorLibrary G

/-- The constants of the binary. -/
structure CoinInputs (G : Program) (S : Given) : Prop where
  /-- The records of the opcodes. -/
  table : OpcodeRecords G S
  /-- The type `UtxoEntry`. -/
  entry : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType
  /-- The type `SpentTxOut`. -/
  spent : Constant S btcdRV64SpentOutTypeBase btcdRV64SpentOutType
  /-- The type `wire.OutPoint`. -/
  outPoint : Constant S btcdRV64OutPointTypeBase btcdRV64OutPointType
  /-- The limits of the consensus rules and the zero hash. -/
  gl : Globals G S
  /-- Other types. -/
  types : BtcdTypes S
  /-- The types of the functions that hash. -/
  types' : MerkleTypes S

/-- The code of the functions that change the coins. -/
structure CoinCode (p : Permissions) (m : Memory) : Prop where
  /-- The jumps to other packages. -/
  jumps : Linked p BtcdJumpsRV64.image m
  /-- The functions for the block index. -/
  reads : Linked p BtcdIndexRV64.image m
  /-- The tokenizer. -/
  sigs : Linked p BtcdSigOpsRV64.image m
  /-- The functions for scripts. -/
  scripts : Linked p BtcdScriptRV64.image m
  /-- The functions for the ids. -/
  merkle : Linked p BtcdMerkleRV64.image m
  /-- The functions for the sizes. -/
  sizes : Linked p BtcdSizesRV64.image m
  /-- The jump to `convTnoptr`. -/
  sanity : Linked p BtcdSanityRV64.image m
  /-- The functions for the coins. -/
  coins : Linked p BtcdCoinsRV64.image m

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {r : Nat → Word}
  {m m' heap : Memory} {t : CoinTable} {sp v b p : Word} {depth k n i height : Nat}
  {w l new hs ks : List (Word × Nat)} {bs : List Word} {txs : List Tx} {tx : Tx}
  {post : State → Prop}

/-- The code stays. -/
theorem CoinCode.frozen {p : Permissions} (h : CoinCode p m) (frozen : Frozen p m heap) :
    CoinCode p heap := by
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, coins⟩ := h
  rv_transport frozen
  exact ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, coins⟩

/-- `AddTxOuts` for the transaction with the number `i`. The ranges `ks` stay as they are. -/
theorem leads_callAddAll (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l hs m)
    (other : Pool G S A sp l ks m) (far : ∀ s ∈ hs, Away s ks) (code : CoinCode G.p m')
    (coins : BlockCoins G S V m' p bs txs hs t n) (one : bs[i]? = some b)
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread) (at10 : r 10 = v)
    (at11 : r 11 = b) (at_ : r 12 = BitVec.ofNat 64 height)
    (deep : G.deep + 584 ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(v, 8)] l)
    (cheap : idCost G tx + addCost G V tx.body.outputs.val.length n ≤ k)
    (args : Owned G.p.readable G.p.writable 8 (sp + 8#64, 24))
    (view : Shown G.p.readable 8 (v, 8)) (map : readLE m' v 8 = p)
    (off : Away (sp + 8#64, 24) [(v, 8)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new
        (k - (idCost G tx + addCost G V tx.body.outputs.val.length n)) heap →
      Still S.I S.start heap → Spares l [(sp + 8#64, 24)] m' heap →
      Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ hs',
        BlockCoins G S V heap p bs txs hs'
          (t.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates)
          (n + tx.body.outputs.val.length) ∧
        Pool G S A sp l hs' heap ∧ (∀ s ∈ hs', Away s ks) ∧
          ∀ s ∈ hs', Fresh G A.mem heap hs s) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64CoinAddAllBase, r, m'⟩ post := by
  subst top at10 at11
  obtain ⟨cs, vs, rfl, coins, ids, clear⟩ := coins
  have ready := now.ready_pool pool stores link rfl thread sub use own deep cheap
    ⟨by simpa using off, trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 24)]) now pool other far
    (leads_coinAddAll lib.rt lib.tokens lib.blocks lib.msg lib.maps gl.table gl.entry gl.gl
      gl.types gl.types' code.jumps code.reads code.sigs code.scripts code.merkle code.sizes
      code.coins ready pool.able (fun s mem q one x hit other' => ?_) clear args view map coins
      ids one two small few short at_ low)
    stores rfl thread sub use inner cheap
    fun q heap top thread was after still spares out frozen => ?_
  · obtain ⟨u, two, part⟩ := own q one
    exact pool.away s mem u two x hit (part x other')
  · obtain ⟨renew, other, same, cs', vs', coins, ids, fresh, clear, fresh'⟩ := out
    refine next q heap top thread was after still spares ⟨other, same,
      cs' ++ (boxCells bs ++ vs'), ⟨cs', vs', rfl, coins, ids, clear⟩, renew _ fun s mem => ?_⟩
      frozen
    rcases List.mem_append.mp mem with mem | mem
    · exact (fresh s mem).more fun _ => List.mem_append_left _
    · exact (fresh' s mem).more fun _ => List.mem_append_right _

end BtcLean.Impl.ISA.RV64.Chain
