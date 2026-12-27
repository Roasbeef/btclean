import BtcLean.Impl.ISA.RV64.Chain.Go.BestSite
import BtcLean.Impl.ISA.RV64.Chain.Go.Coins
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice
import BtcLean.Impl.ISA.RV64.Chain.Go.ViewIn
import BtcLean.Impl.ISA.X86.Chain.BlockPasses
import BtcLean.Impl.ISA.X86.Chain.BtcdLock
import BtcLean.Impl.ISA.X86.Chain.Go.Database
import BtcLean.Impl.ISA.X86.Chain.Go.Freeze
import BtcLean.Impl.ISA.X86.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.Verdict

/-!
  # The functions of btcd that connect a block

  The function connectBestChain chooses the best chain. It calls these functions for the
  checks that need coins and for the change of the coins. Each field is the theorem that a
  proof of the machine code of the function would give. The addresses are those of the
  linked binary.

  The fields assume that the database works, so no function returns an error of the
  database.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Able BestSite ChainAt CoinState CoinView Coins Extends Fresh Given IndexView Off ViewIn)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

/-- The functions for the coins. The BlockChain is at `b`. -/
structure CoinLibrary (G : Program) (V : IndexView) (C : CoinView) (b : Word) : Prop where
  /-- More blocks and coins take more memory. -/
  mono : Monotone C.cost
  /-- Only the ranges matter. -/
  same : ∀ {S m m' cs c}, C.holds S m b cs c → (∀ s ∈ cs, Same s m m') → C.holds S m' b cs c
  /-- There may be more ranges that nobody uses. -/
  more : ∀ {S m cs cs' c}, C.holds S m b cs c → (∀ s ∈ cs, s ∈ cs') → C.holds S m b cs' c
  /-- There may be more inputs. -/
  extend : ∀ {S S' m cs c}, C.holds S m b cs c → Extends S S' → C.holds S' m b cs c
  /-- Nobody has to know a loaded object. -/
  forget : ∀ {S m cs c c'}, C.holds S m b cs c → c'.chain = c.chain → c'.stored = c.stored →
    (∀ x B n, c'.blocks x B n → c.blocks x B n) → (∀ x B, c'.spent x B → c.spent x B) →
    (c'.view = c.view ∧ c'.inputs = c.inputs ∨ c'.view = none ∧ c'.inputs = none) →
    c'.ahead = c.ahead → c'.count = c.count → C.holds S m b cs c'
  /-- Only the ranges of an empty map matter. -/
  empty_same : ∀ {m m' d hs}, C.empty m d hs → (∀ s ∈ hs, Same s m m') → C.empty m' d hs
  /-- A UtxoViewpoint with an empty map shows the coins of the cache. Its hash is that of
  the last block. -/
  view : ∀ {S m cs c p d hs}, C.holds S m b cs c → c.ahead = none → C.empty m d hs →
    readLE m p 8 = d → Owned (reads G.p) (writes G.p) 8 (p, 40) →
    (∀ h, (C.after c.chain).headers.head? = some h → ∀ k (lt : k < h.hash.bytes.length),
      m (p + 8#64 + BitVec.ofNat 64 k) = h.hash.bytes[k].toBitVec) →
    (∀ s ∈ hs, Away s [(p, 40)]) → Away (p, 40) cs → (∀ s ∈ hs, Away s cs) →
    C.holds S m b ((p, 40) :: (hs ++ cs)) { c with view := some (p, c.chain), inputs := none }
  /-- `makemap_small` returns an empty map for the entries of a view. -/
  small : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word), Ready G S r m []
    [] G.deep G.fee →
    Leads G.p G.lib ⟨0x486580#64, r, g, m, fs⟩
      (Returned G ⟨0x486580#64, r, g, m, fs⟩ [] G.fee fun q heap =>
        ∃ hs, (∀ s ∈ hs, Fresh G.base m heap [] s) ∧ C.empty heap (q 0) hs)
  /-- `checkConnectBlock` checks the block behind the blocks of the view. If the block
  is right, then the view shows the coins behind it. -/
  check : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (cs : List (Word × Nat)) (c : CoinState) (B : BtcLean.Block) (l : List BtcLean.Block),
    Ready G S r m [(r 4 + 8#64, 40)] cs C.deep (C.cost (c.count + B.size)) →
    (∀ s ∈ cs, Able G.base S s) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40) → r 0 = b →
    ChainAt G.base S (r 3) (B.header :: (C.after l).headers) → C.holds S m b cs c →
    c.ahead = none → c.blocks (r 1) B (l.length + 1) → c.view = some (r 7, l) → r 6 = 0#64 →
    BlockPasses C.pow C.params (C.after l) B → B.header.hash ≠ C.params.genesis.header.hash →
    Linked G.p C.code m →
    Leads G.p G.lib ⟨0x7c5080#64, r, g, m, fs⟩
      (Returned G ⟨0x7c5080#64, r, g, m, fs⟩ ((r 4 + 8#64, 40) :: cs) (C.cost (c.count + B.size))
        fun q heap => Verdict (C.accepts (C.after l) B) (q 0) ∧
          (C.accepts (C.after l) B → Coins G.base C S b cs (c.count + B.size) m heap
            { c with view := some (r 7, B :: l), inputs := none }) ∧
          (¬C.accepts (C.after l) B → Coins G.base C S b cs (c.count + B.size) m heap
            { c with view := none, inputs := none }))
  /-- `countSpentOutputs` counts the inputs of the block without the one of the
  coinbase. -/
  count : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (cs : List (Word × Nat)) (c : CoinState) (B : BtcLean.Block) (n : Nat),
    Ready G S r m [(r 4 + 8#64, 8)] cs C.deep (C.cost (c.count + B.size)) →
    (∀ s ∈ cs, Able G.base S s) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8) →
    C.holds S m b cs c → c.blocks (r 0) B n → B.txs.val ≠ [] →
    Linked G.p C.code m →
    Leads G.p G.lib ⟨0x7a5c80#64, r, g, m, fs⟩
      (Returned G ⟨0x7a5c80#64, r, g, m, fs⟩ ((r 4 + 8#64, 8) :: cs) (C.cost (c.count + B.size))
        fun q heap => q 0 = BitVec.ofNat 64 (spendCount B) ∧
          Coins G.base C S b cs (c.count + B.size) m heap c)
  /-- `(*utxoCache).connectTransactions` changes the coins of the cache. It adds the coins
  that the block has spent to the slice at RCX, which is empty before. If a coin is
  missing, then the function returns an error that is no RuleError, and nothing is said
  about the coins. -/
  store : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (cs : List (Word × Nat)) (c : CoinState) (B : BtcLean.Block) (cap : Nat),
    Ready G S r m [(r 4 + 8#64, 24), (r 1, 24)] cs C.deep (C.cost (c.count + B.size)) →
    (∀ s ∈ cs, Able G.base S s) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24) →
    Within S.I (b + 184#64, 8) → r 0 = S.data (b + 184#64) → C.holds S m b cs c →
    c.ahead = none → c.blocks (r 3) B (c.chain.length + 1) →
    BlockPasses C.pow C.params (C.after c.chain) B →
    Owned (reads G.p) (writes G.p) 8 (r 1, 24) → readLE m (r 1 + 8#64) 8 = 0#64 →
    readLE m (r 1 + 16#64) 8 = BitVec.ofNat 64 cap →
    (readLE m (r 1) 8, 40 * cap) ∈ cs →
    Owned (reads G.p) (writes G.p) 8 (readLE m (r 1) 8, 40 * cap) → cap = spendCount B →
    Linked G.p C.code m →
    Leads G.p G.lib ⟨0x7bdf60#64, r, g, m, fs⟩
      (Returned G ⟨0x7bdf60#64, r, g, m, fs⟩ ([(r 4 + 8#64, 24), (r 1, 24)] ++ cs)
        (C.cost (c.count + B.size)) fun q heap =>
          (C.exist (C.after c.chain) B → q 0 = 0#64 ∧
            Coins G.base C S b cs (c.count + B.size) m heap { c with
              ahead := some B
              view := none
              inputs := none
              spent := fun x B' => c.spent x B' ∨
                x = (readLE heap (r 1) 8, readLE heap (r 1 + 8#64) 8) ∧ B' = B }) ∧
          (¬C.exist (C.after c.chain) B → q 0 ≠ 0#64 ∧ q 0 ≠ ruleErrorTable))
  /-- `connectBlock` saves the block index, appends the block to the best chain and saves
  the new state. The slice with the spent coins has its three words in RDI, RSI and
  R8. The ranges `ks` have the status bytes of the changed nodes. -/
  connect : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word) (i v p t d : Word)
      (cap : Nat) (l : List BlockHeader) (ks hs cs : List (Word × Nat)) (K : Finset Word)
      (c : CoinState) (B : BtcLean.Block),
    Ready G S r m [(r 4 + 8#64, 48), (i + 24#64, 24), (i + 56#64, 8), (v, 32)]
      (ks ++ (p, 8 * cap) :: (hs ++ cs)) C.deep (C.cost (c.count + B.size)) →
    (∀ s ∈ (p, 8 * cap) :: (hs ++ cs), Away s ks) → (∀ s ∈ ks, Off G.base s) →
    (∀ s ∈ (p, 8 * cap) :: (hs ++ cs), Able G.base S s) → Away (p, 8 * cap) (hs ++ cs) →
    (∀ s ∈ hs, Away s cs) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48) → r 0 = b →
    BestSite G.base S b i v → LockAt m (i + 24#64) 0#64 0#64 0#64 → readLE m (i + 56#64) 8 = d →
    V.marks m d hs K → (∀ x ∈ K, (x + 112#64, 1) ∈ ks ∧ ∃ h a, ChainAt G.base S x (h :: a)) →
    readLE m v 4 = 0#64 → ViewIn G.base S m v p t cap l →
    Owned (reads G.p) (writes G.p) 8 (p, 8 * cap) → l = (C.after c.chain).headers →
    ChainAt G.base S (r 3) (B.header :: l) → C.holds S m b cs c → c.ahead = some B →
    c.blocks (r 1) B (c.chain.length + 1) → c.spent (r 7, r 6) B →
    BlockPasses C.pow C.params (C.after c.chain) B → C.exist (C.after c.chain) B →
    Linked G.p C.code m →
    Leads G.p G.lib ⟨0x7a4b20#64, r, g, m, fs⟩
      (Returned G ⟨0x7a4b20#64, r, g, m, fs⟩
        ([(r 4 + 8#64, 48), (i + 24#64, 24), (i + 56#64, 8), (v, 32)] ++
          ((p, 8 * cap) :: (hs ++ cs))) (C.cost (c.count + B.size))
        fun q heap => q 0 = 0#64 ∧ LockAt heap (i + 24#64) 0#64 0#64 0#64 ∧
          readLE heap v 4 = 0#64 ∧ ∃ p' cap' hs' cs' k, k ≤ c.count + B.size ∧
            (∀ s ∈ (p', 8 * cap') :: (hs' ++ cs'),
              Fresh G.base m heap ((p, 8 * cap) :: (hs ++ cs)) s) ∧
            Away (p', 8 * cap') (hs' ++ cs') ∧ (∀ s ∈ hs', Away s cs') ∧
            V.marks heap (readLE heap (i + 56#64) 8) hs' ∅ ∧
            ViewIn G.base S heap v p' (r 3) cap' (B.header :: l) ∧
            Owned (reads G.p) (writes G.p) 8 (p', 8 * cap') ∧
            C.holds S heap b cs' { c with
              chain := B :: c.chain
              ahead := none
              view := none
              inputs := none
              count := k })

end BtcLean.Impl.ISA.X86.Chain
