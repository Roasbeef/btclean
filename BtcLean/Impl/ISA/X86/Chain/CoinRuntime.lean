import BtcLean.Impl.ISA.X86.Chain.BtcdCoinAddAll
import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoins
import BtcLean.Impl.ISA.X86.Chain.Go.ErrorLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.HashLibrary

/-!
  # What btcd's functions for the coins of a block rely on

  The functions that connect the transactions of a block call each other. All of them need the
  same parts of the runtime, the same constants and the same code.

  Checked claims:
  * `CoinCode.frozen`: the code stays.
  * `leads_callAddAll`: a call of `AddTxOuts` for one transaction of a block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Constant Fresh Given Now Pool
  boxCells)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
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
  entry : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType
  /-- The type `SpentTxOut`. -/
  spent : Constant S btcdAMD64SpentOutTypeBase btcdAMD64SpentOutType
  /-- The type `wire.OutPoint`. -/
  outPoint : Constant S btcdAMD64OutPointTypeBase btcdAMD64OutPointType
  /-- The limits of the consensus rules and the zero hash. -/
  gl : Globals G S
  /-- Other types. -/
  types : BtcdTypes S
  /-- The types of the functions that hash. -/
  types' : MerkleTypes S

/-- The code of the functions that change the coins. -/
structure CoinCode (G : Program) (m : Memory) : Prop where
  /-- The tokenizer. -/
  sigs : Linked G.p BtcdSigOpsAMD64.image m
  /-- The functions for scripts. -/
  scripts : Linked G.p BtcdScriptAMD64.image m
  /-- The functions for the ids. -/
  merkle : Linked G.p BtcdMerkleAMD64.image m
  /-- The functions for the sizes. -/
  sizes : Linked G.p BtcdSizesAMD64.image m
  /-- The functions for the coins. -/
  coins : Linked G.p BtcdCoinsAMD64.image m

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {r : Nat → Word}
  {m m' heap : Memory} {t : CoinTable} {sp v b p : Word} {depth k n i height : Nat}
  {w l new hs ks : List (Word × Nat)} {bs : List Word} {txs : List Tx} {tx : Tx}
  {post : State → Prop}
  {g : Flags} {fs : Word}

/-- The code stays. -/
theorem CoinCode.frozen (h : CoinCode G m) (frozen : Frozen (user G.p) m heap) :
    CoinCode G heap := by
  obtain ⟨sigs, scripts, merkle, sizes, coins⟩ := h
  x_transport frozen
  exact ⟨sigs, scripts, merkle, sizes, coins⟩

/-- `AddTxOuts` for the transaction with the number `i`. The ranges `ks` stay as they are. -/
theorem leads_callAddAll (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l hs m)
    (other : Pool G.base S A sp l ks m) (far : ∀ s ∈ hs, Away s ks) (code : CoinCode G m')
    (coins : BlockCoins G.base S V m p bs txs hs t n) (one : bs[i]? = some b)
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread) (at10 : r 0 = v)
    (at11 : r 3 = b) (at_ : r 1 = BitVec.ofNat 64 height)
    (deep : G.deep + 632 ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(v, 8)] l)
    (own' : Covered [(sp, 8)] l)
    (cheap : idCost G tx + addCost G V tx.body.outputs.val.length n ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 24))
    (view : Shown (reads G.p) 8 (v, 8)) (map : readLE m' v 8 = p)
    (off : Away (sp + 8#64, 24) [(v, 8)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new
        (k - (idCost G tx + addCost G V tx.body.outputs.val.length n)) heap →
      Still S.I S.start heap → Spares l [(sp + 8#64, 24)] m' heap →
      Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ hs',
        BlockCoins G.base S V heap p bs txs hs'
          (t.putAll ⟨height, decide tx.Coinbase⟩ tx.body.creates)
          (n + tx.body.outputs.val.length) ∧
        Pool G.base S A sp l hs' heap ∧ (∀ s ∈ hs', Away s ks) ∧
          ∀ s ∈ hs', Fresh G.base A.mem heap hs s) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64CoinAddAllBase, r, g, m', fs⟩ post := by
  subst top at10 at11
  replace coins := coins.same lib.maps (pool.same inner stores)
  obtain ⟨cs, vs, rfl, coins, ids, beside⟩ := coins
  have wide : Covered [(r 4, 8), (r 0, 8)] l := List.forall_mem_cons.mpr ⟨own' _ (.head _), own⟩
  have ready := ready_pool now pool stores link high clear forward low_zero high_zero rfl
    thread sub use own deep cheap ⟨by simpa using off, trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 24)]) now pool other far
    (leads_coinAddAll lib.rt lib.tokens lib.blocks lib.msg lib.maps gl.table gl.entry gl.gl
      gl.types gl.types' code.sigs code.scripts code.merkle code.sizes
      code.coins ready pool.able (pool.less wide).away beside args view map coins
      ids one two small few short at_ low)
    stores rfl sub use inner cheap
    fun q g heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, other, bytes, cs', vs', coins, ids, fresh, clear, fresh'⟩ := out
  refine next q g heap top same forward was after still spares ⟨other, bytes,
    cs' ++ (boxCells bs ++ vs'), ⟨cs', vs', rfl, coins, ids, clear⟩, renew _ fun s mem => ?_⟩
    frozen
  rcases List.mem_append.mp mem with mem | mem
  · exact (fresh s mem).more fun _ => List.mem_append_left _
  · exact (fresh' s mem).more fun _ => List.mem_append_right _

end BtcLean.Impl.ISA.X86.Chain
