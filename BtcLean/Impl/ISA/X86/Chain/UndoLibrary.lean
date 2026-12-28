import BtcLean.Impl.ISA.X86.Chain.CoinLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.StoreSite

/-!
  # The functions of btcd that remove a block

  The function reorganizeChain removes the last blocks of the best chain and connects the
  blocks of another chain. Before that, the function verifyReorganizationValidity loads
  all these blocks and checks them. Both functions call the functions of this module. Each
  field is the theorem that a proof of the machine code of the function would give.

  The fields assume that the database works, so no function returns an error of the
  database.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Able BestSite ChainAt CoinState CoinView Coins Fresh Given IndexView Lasting Off ViewIn)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

/-- The functions that load and remove blocks. The BlockChain is at `b`. The method `View`
of its database is at `f`. -/
structure UndoLibrary (G : Program) (V : IndexView) (C : CoinView) (b f : Word) : Prop where
  /-- `View` runs the closure at RBX, which loads the block of the node at `n`. The closure
  writes the pointer to the block to `x`. Two functions at different addresses have the
  same code. -/
  load : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word) (x n : Word)
      (cs : List (Word × Nat)) (c : CoinState) (B : BtcLean.Block) (a : List BlockHeader),
    Ready G S r m [(r 4 + 8#64, 16), (x, 8)] ((r 3, 24) :: cs) C.deep
      (C.cost (c.count + B.size)) →
    (∀ s ∈ cs, Able G.base S s) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16) →
    Owned (reads G.p) (writes G.p) 8 (x, 8) → StoreSite G S b f →
    r 0 = readLE S.start (b + 40#64) 8 → Shown (reads G.p) 8 (r 3, 24) →
    (readLE m (r 3) 8 = 0x7aa660#64 ∨ readLE m (r 3) 8 = 0x7aa520#64) →
    readLE m (r 3 + 8#64) 8 = x → readLE m (r 3 + 16#64) 8 = n →
    ChainAt G.base S n (B.header :: a) → C.holds S m b cs c → c.stored B.header.hash = some B →
    Linked G.p C.code m →
    Leads G.p G.lib ⟨f, r, g, m, fs⟩
      (Returned G ⟨f, r, g, m, fs⟩ ([(r 4 + 8#64, 16), (x, 8)] ++ cs) (C.cost (c.count + B.size))
        fun q heap => q 0 = 0#64 ∧ Coins G.base C S b cs (c.count + B.size) m heap { c with
          blocks := fun y B' n' => c.blocks y B' n' ∨
            y = readLE heap x 8 ∧ B' = B ∧ n' = a.length })
  /-- `View` runs the closure at RBX, which loads the coins that a block of the best chain
  has spent. The pointer to the block is at `x`. The closure writes the slice with the
  coins to `y` and an error to `z`. -/
  spent : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word) (x y z : Word)
      (cs : List (Word × Nat)) (c : CoinState) (B : BtcLean.Block) (n : Nat),
    Ready G S r m [(r 4 + 8#64, 16), (y, 24), (z, 16)] ((r 3, 32) :: (x, 8) :: cs) C.deep
      (C.cost (c.count + B.size)) →
    (∀ s ∈ cs, Able G.base S s) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16) →
    Owned (reads G.p) (writes G.p) 8 (y, 24) → Owned (reads G.p) (writes G.p) 8 (z, 16) →
    StoreSite G S b f → r 0 = readLE S.start (b + 40#64) 8 → Shown (reads G.p) 8 (r 3, 32) →
    readLE m (r 3) 8 = 0x7aa5a0#64 → readLE m (r 3 + 8#64) 8 = y →
    readLE m (r 3 + 16#64) 8 = z → readLE m (r 3 + 24#64) 8 = x →
    Shown (reads G.p) 8 (x, 8) → C.holds S m b cs c → c.blocks (readLE m x 8) B n →
    B ∈ c.chain → Linked G.p C.code m →
    Leads G.p G.lib ⟨f, r, g, m, fs⟩
      (Returned G ⟨f, r, g, m, fs⟩ ([(r 4 + 8#64, 16), (y, 24), (z, 16)] ++ cs)
        (C.cost (c.count + B.size)) fun q heap => q 0 = 0#64 ∧
          Coins G.base C S b cs (c.count + B.size) m heap { c with
            spent := fun w B' => c.spent w B' ∨
              w = (readLE heap y 8, readLE heap (y + 8#64) 8) ∧ B' = B })
  /-- The method `Hash` returns the address of the hash of the block. The hash is an input, a
  part of the ranges `cs` or a new object. -/
  hash : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (cs : List (Word × Nat)) (c : CoinState) (B : BtcLean.Block) (n : Nat),
    Ready G S r m [(r 4 + 8#64, 8)] cs C.deep (C.cost (c.count + B.size)) →
    (∀ s ∈ cs, Able G.base S s) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8) →
    C.holds S m b cs c → c.blocks (r 0) B n → Linked G.p C.code m →
    Leads G.p G.lib ⟨0x77bde0#64, r, g, m, fs⟩
      (Returned G ⟨0x77bde0#64, r, g, m, fs⟩ ((r 4 + 8#64, 8) :: cs) (C.cost (c.count + B.size))
        fun q heap => Shown (reads G.p) 1 (q 0, 32) ∧ Lasting G.base heap (q 0, 32) ∧
          (∀ x, Hits (q 0, 32) x → G.heap.live m x → S.I x ∨ ∃ s ∈ cs, Hits s x) ∧
          (∀ k (lt : k < B.header.hash.bytes.length),
            heap (q 0 + BitVec.ofNat 64 k) = B.header.hash.bytes[k].toBitVec) ∧
          Coins G.base C S b cs (c.count + B.size) m heap c)
  /-- The method `fetchInputUtxos` of a view adds the entries for the coins that the block
  spends. -/
  fetch : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (cs : List (Word × Nat)) (c : CoinState) (B : BtcLean.Block) (n : Nat)
      (l l' : List BtcLean.Block),
    Ready G S r m [(r 4 + 8#64, 24)] cs C.deep (C.cost (c.count + B.size)) →
    (∀ s ∈ cs, Able G.base S s) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24) →
    Within S.I (b + 184#64, 8) → r 3 = S.data (b + 184#64) → C.holds S m b cs c →
    c.ahead = none → c.blocks (r 1) B n → c.view = some (r 0, l) →
    BlockPasses C.pow C.params (C.after l') B → Linked G.p C.code m →
    Leads G.p G.lib ⟨0x7c83c0#64, r, g, m, fs⟩
      (Returned G ⟨0x7c83c0#64, r, g, m, fs⟩ ((r 4 + 8#64, 24) :: cs) (C.cost (c.count + B.size))
        fun q heap => q 0 = 0#64 ∧
          Coins G.base C S b cs (c.count + B.size) m heap { c with inputs := some B })
  /-- The method `disconnectTransactions` of a view removes the coins that its last block
  has created. It restores the coins that the block has spent. -/
  undo : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (cs : List (Word × Nat)) (c : CoinState) (B : BtcLean.Block) (l : List BtcLean.Block),
    Ready G S r m [(r 4 + 8#64, 56)] cs C.deep (C.cost (c.count + B.size)) →
    (∀ s ∈ cs, Able G.base S s) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56) →
    r 3 = readLE S.start (b + 32#64) 8 → r 1 = readLE S.start (b + 40#64) 8 →
    C.holds S m b cs c → c.ahead = none → c.blocks (r 7) B (l.length + 1) →
    c.spent (r 6, r 8) B → c.view = some (r 0, B :: l) → c.inputs = some B →
    BlockPasses C.pow C.params (C.after l) B → Linked G.p C.code m →
    Leads G.p G.lib ⟨0x7c76e0#64, r, g, m, fs⟩
      (Returned G ⟨0x7c76e0#64, r, g, m, fs⟩ ((r 4 + 8#64, 56) :: cs) (C.cost (c.count + B.size))
        fun q heap => q 0 = 0#64 ∧ Coins G.base C S b cs (c.count + B.size) m heap
          { c with view := some (r 0, l), inputs := none })
  /-- The method `connectTransactions` of a view spends the coins of the next block and
  adds those that the block creates. -/
  redo : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
      (cs : List (Word × Nat)) (c : CoinState) (B : BtcLean.Block) (l : List BtcLean.Block),
    Ready G S r m [(r 4 + 8#64, 24)] cs C.deep (C.cost (c.count + B.size)) →
    (∀ s ∈ cs, Able G.base S s) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24) →
    r 1 = 0#64 → C.holds S m b cs c → c.ahead = none → c.blocks (r 3) B (l.length + 1) →
    c.view = some (r 0, l) → c.inputs = some B → BlockPasses C.pow C.params (C.after l) B →
    C.exist (C.after l) B → Linked G.p C.code m →
    Leads G.p G.lib ⟨0x7c73c0#64, r, g, m, fs⟩
      (Returned G ⟨0x7c73c0#64, r, g, m, fs⟩ ((r 4 + 8#64, 24) :: cs) (C.cost (c.count + B.size))
        fun q heap => q 0 = 0#64 ∧ Coins G.base C S b cs (c.count + B.size) m heap
          { c with view := some (r 0, B :: l), inputs := none })
  /-- `disconnectBlock` saves the block index and the coins of the view. Then it removes
  the last block from the best chain. The block before it is `P`. The ranges `ks` have the
  status bytes of the changed nodes. -/
  remove : ∀ (S : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word) (i v p d : Word)
      (cap : Nat) (l : List BlockHeader) (ks hs cs : List (Word × Nat)) (K : Finset Word)
      (c : CoinState) (B P : BtcLean.Block) (rest : List BtcLean.Block),
    Ready G S r m [(r 4 + 8#64, 32), (i + 24#64, 24), (i + 56#64, 8), (v, 32)]
      (ks ++ (p, 8 * cap) :: (hs ++ cs)) C.deep (C.cost (c.count + (B.size + P.size))) →
    (∀ s ∈ (p, 8 * cap) :: (hs ++ cs), Away s ks) → (∀ s ∈ ks, Off G.base s) →
    (∀ s ∈ (p, 8 * cap) :: (hs ++ cs), Able G.base S s) → Away (p, 8 * cap) (hs ++ cs) →
    (∀ s ∈ hs, Away s cs) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32) → r 0 = b →
    BestSite G.base S b i v → StoreSite G S b f → LockAt m (i + 24#64) 0#64 0#64 0#64 →
    readLE m (i + 56#64) 8 = d → V.marks m d hs K →
    (∀ x ∈ K, (x + 112#64, 1) ∈ ks ∧ ∃ h a, ChainAt G.base S x (h :: a)) → readLE m v 4 = 0#64 →
    ViewIn G.base S m v p (r 3) cap (B.header :: P.header :: l) →
    Owned (reads G.p) (writes G.p) 8 (p, 8 * cap) →
    P.header :: l = (C.after rest).headers → C.holds S m b cs c → c.chain = B :: rest →
    c.ahead = none → c.view = some (r 7, rest) → c.blocks (r 1) B (rest.length + 1) →
    c.stored P.header.hash = some P → BlockPasses C.pow C.params (C.after rest) B →
    Linked G.p C.code m →
    Leads G.p G.lib ⟨0x7a8460#64, r, g, m, fs⟩
      (Returned G ⟨0x7a8460#64, r, g, m, fs⟩
        ([(r 4 + 8#64, 32), (i + 24#64, 24), (i + 56#64, 8), (v, 32)] ++
          ((p, 8 * cap) :: (hs ++ cs))) (C.cost (c.count + (B.size + P.size)))
        fun q heap => q 0 = 0#64 ∧ LockAt heap (i + 24#64) 0#64 0#64 0#64 ∧
          readLE heap v 4 = 0#64 ∧ ∃ p' cap' hs' cs' k, k ≤ c.count + (B.size + P.size) ∧
            (∀ s ∈ (p', 8 * cap') :: (hs' ++ cs'),
              Fresh G.base m heap ((p, 8 * cap) :: (hs ++ cs)) s) ∧
            Away (p', 8 * cap') (hs' ++ cs') ∧ (∀ s ∈ hs', Away s cs') ∧
            V.marks heap (readLE heap (i + 56#64) 8) hs' ∅ ∧
            ViewIn G.base S heap v p' (S.data (r 3)) cap' (P.header :: l) ∧
            Owned (reads G.p) (writes G.p) 8 (p', 8 * cap') ∧
            C.holds S heap b cs' { c with
              chain := rest
              inputs := none
              spent := fun w B' => c.spent w B' ∧ B' ∈ rest
              count := k })

end BtcLean.Impl.ISA.X86.Chain
