import BtcLean.Impl.ISA.X86.Chain.Go.Weaken
import BtcLean.Impl.ISA.X86.Chain.HoldCall
import BtcLean.Impl.ISA.X86.Chain.UndoLibrary

/-!
  # Calls in a reorganization that load a block or change the view on x86-64

  The number `T` bounds the size of the coins and of the view during the whole function, so
  each call has the same cost.

  Checked claims:
  * `HoldCall.grown`: a call may change the coins. It has a fixed cost.
  * `HoldCore.beside`: an object that is not on the stack does not meet the frame.
  * `HoldCore.lasting`: such an object stays in use if the function writes its own ranges.
  * `HoldCall.load`: the database loads a block.
  * `HoldCall.spent`: it loads the coins that a block has spent.
  * `HoldCall.hash`: the method `Hash` returns the hash of a block.
  * `HoldCall.fetch`: `fetchInputUtxos` looks up the coins that a block spends.
  * `HoldCall.undo`: `disconnectTransactions` removes a block from the view.
  * `HoldCall.redo`: `connectTransactions` adds a block to the view.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Able ChainAt CoinState CoinView Coins Given IndexView Lasting Separate live_same)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n rs : List (Word × Nat)} {s : BestStore} {t pc g fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k N T : Nat} {q : Nat → Word} {o : Flags}
  {m : Memory}
  {post : State → Prop} {out : (Nat → Word) → Memory → Prop} {B : BtcLean.Block}

/-- The function goes on behind a call that writes the ranges `rs` and may move the coins. -/
abbrev HoldTurns (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (f n rs : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (N depth e : Nat) (m : Memory) (fs : Word)
    (out : (Nat → Word) → Memory → Prop) (c : (Nat → Word) → Memory → CoinState)
    (post : State → Prop) : Prop :=
  ∀ cs k q g heap, k ≤ N ∧ out q heap →
    HoldRun G V C S H f n { s with coins := cs } t l W { c q heap with count := k } depth e q heap →
    Spares f rs m heap → Frozen (user G.p) m heap →
    Leads G.p G.lib ⟨readLE m H.sp 8, q, g, heap, fs⟩ post

/-- A call may change the coins and some ranges of the function. Its cost has a bound. -/
theorem HoldCall.grown {out' : (Nat → Word) → Memory → CoinState}
    (h : HoldCall G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b)
    (call : Leads G.p G.lib ⟨pc, q, o, m, fs⟩
      (Returned G ⟨pc, q, o, m, fs⟩ (rs ++ s.coins) (C.cost N)
      fun q' heap => out q' heap ∧ Coins G.base C S H.b s.coins N m heap (out' q' heap)))
    (sub : Covered rs f) (fits : N ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n rs s t l W N depth (e - C.cost T) m fs out out' post) :
    Leads G.p G.lib ⟨pc, q, o, m, fs⟩ post :=
  have le := coins.mono fits
  h.turn lib call sub (le.trans cheap) fun cs k q g heap out run spares frozen =>
    next cs k q g heap out (run.less (List.Sublist.refl _) (fun r mem => ⟨r, mem, .refl⟩)
      (Nat.sub_le_sub_left le _)) spares frozen

/-- The coins are ranges that the program may write. -/
theorem HoldCall.able (h : HoldCall G V C S H f n s t l W c depth e q m) :
    ∀ r ∈ s.coins, Able G.base S r := fun r mem => h.pool.able r (BestStore.coins_sub mem)

/-- An object that is not on the stack does not meet the frame. -/
theorem HoldCore.beside (h : HoldCore G V C S H f n s t l W c depth e m) {r : Word × Nat}
    {k : Nat} (last : Lasting G.base m r) (high : H.sp.toNat + k ≤ G.top) : Apart r (H.sp, k) :=
  fun x hit other => by
    have low : G.heap.floor + depth ≤ H.sp.toNat := h.now.stack.low
    have := G.top_le
    have at_ : (x - H.sp).toNat < k := other
    have : x.toNat < G.heap.floor ∨ G.top ≤ x.toNat := (last x hit).2.2
    have := H.sp.isLt
    have := x.isLt
    rw [BitVec.toNat_sub] at at_
    omega

/-- The function can write its own ranges. An object stays in use. -/
theorem HoldCore.lasting (h : HoldCore G V C S H f n s t l W c depth e m) {m' : Memory}
    {r : Word × Nat} (last : Lasting G.base m r) (stores : Changes f m m') : Lasting G.base m' r :=
  last.grown fun x => by
    rw [live_same (S := S) (fun u mem => h.now.able u (.tail _ (.tail _ (.tail _ mem)))) stores]
    exact id

/-- The database loads the block of a node. The closure at RBX stores the pointer. -/
theorem HoldCall.load {x y : Word} {a : List BlockHeader}
    (run : HoldCall G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (code : Linked G.p C.code m) (site : StoreSite G S H.b g) (deep : C.deep ≤ depth)
    (sub : Covered [(q 4 + 8#64, 16), (x, 8)] f) (use : Covered [(q 3, 24)] f)
    (free : Away (H.sp, 8) [(q 4 + 8#64, 16), (x, 8)])
    (separate : Separate [(q 4 + 8#64, 16), (x, 8)] [(q 3, 24)])
    (spill : Owned (reads G.p) (writes G.p) 8 (q 4 + 8#64, 16))
    (cell : Owned (reads G.p) (writes G.p) 8 (x, 8))
    (object : Shown (reads G.p) 8 (q 3, 24))
    (arg : q 0 = readLE S.start (H.b + 40#64) 8)
    (closure : readLE m (q 3) 8 = 0x7aa660#64 ∨ readLE m (q 3) 8 = 0x7aa520#64)
    (one : readLE m (q 3 + 8#64) 8 = x) (two : readLE m (q 3 + 16#64) 8 = y)
    (chain : ChainAt G.base S y (B.header :: a)) (known : c.stored B.header.hash = some B)
      (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 4 + 8#64, 16), (x, 8)] s t l W (c.count + B.size) depth
      (e - C.cost T) m fs (fun q _ => q 0 = 0#64) (fun _ heap => { c with
        blocks := fun y B' n' => c.blocks y B' n' ∨
          y = readLE heap x 8 ∧ B' = B ∧ n' = a.length }) post) :
    Leads G.p G.lib ⟨g, q, o, m, fs⟩ post :=
  run.grown lib coins (undo.load S q o m fs x y s.coins c B a
    (run.ready sub use free deep ((coins.mono fits).trans cheap) separate) run.able spill cell site
    arg object closure one two chain run.coins known code) sub fits cheap next

/-- The database loads the coins that a block of the best chain has spent. -/
theorem HoldCall.spent {x y z : Word} {j : Nat}
    (run : HoldCall G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (code : Linked G.p C.code m) (site : StoreSite G S H.b g) (deep : C.deep ≤ depth)
    (sub : Covered [(q 4 + 8#64, 16), (y, 24), (z, 16)] f) (use : Covered [(q 3, 32), (x, 8)] f)
    (free : Away (H.sp, 8) [(q 4 + 8#64, 16), (y, 24), (z, 16)])
    (separate : Separate [(q 4 + 8#64, 16), (y, 24), (z, 16)] [(q 3, 32), (x, 8)])
    (spill : Owned (reads G.p) (writes G.p) 8 (q 4 + 8#64, 16))
    (cell : Owned (reads G.p) (writes G.p) 8 (y, 24))
    (cell' : Owned (reads G.p) (writes G.p) 8 (z, 16))
    (object : Shown (reads G.p) 8 (q 3, 32)) (object' : Shown (reads G.p) 8 (x, 8))
    (arg : q 0 = readLE S.start (H.b + 40#64) 8) (closure : readLE m (q 3) 8 = 0x7aa5a0#64)
    (one : readLE m (q 3 + 8#64) 8 = y) (two : readLE m (q 3 + 16#64) 8 = z)
    (three : readLE m (q 3 + 24#64) 8 = x) (block : c.blocks (readLE m x 8) B j)
    (mem : B ∈ c.chain) (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 4 + 8#64, 16), (y, 24), (z, 16)] s t l W
      (c.count + B.size) depth (e - C.cost T) m fs (fun q _ => q 0 = 0#64)
      (fun _ heap => { c with spent := fun w B' => c.spent w B' ∨
        w = (readLE heap y 8, readLE heap (y + 8#64) 8) ∧ B' = B }) post) :
    Leads G.p G.lib ⟨g, q, o, m, fs⟩ post :=
  run.grown lib coins (undo.spent S q o m fs x y z s.coins c B j
    (run.ready sub use free deep ((coins.mono fits).trans cheap) separate) run.able spill cell cell'
    site arg object closure one two three object' run.coins block mem code) sub fits cheap next

/-- The method `Hash` returns the address of the hash of a block. -/
theorem HoldCall.hash {j : Nat} (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (code : Linked G.p C.code m) (deep : C.deep ≤ depth) (sub : Covered [(q 4 + 8#64, 8)] f)
    (spill : Owned (reads G.p) (writes G.p) 8 (q 4 + 8#64, 8)) (block : c.blocks (q 0) B j)
      (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 4 + 8#64, 8)] s t l W (c.count + B.size) depth
      (e - C.cost T) m fs (fun q heap => Shown (reads G.p) 1 (q 0, 32) ∧
        Lasting G.base heap (q 0, 32) ∧ Away (q 0, 32) (holdRanges H.i H.v f) ∧
        ∀ k (lt : k < B.header.hash.bytes.length),
          heap (q 0 + BitVec.ofNat 64 k) = B.header.hash.bytes[k].toBitVec) (fun _ _ => c) post) :
    Leads G.p G.lib ⟨0x77bde0#64, q, o, m, fs⟩ post := by
  refine run.grown lib coins ((undo.hash S q o m fs s.coins c B j (run.ready (qs := []) sub
    (fun _ mem => nomatch mem) (by rw [run.regs.top]; region) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill run.coins block code).mono
      fun _ h => h.imp fun _ _ out => ⟨⟨out.1, out.2.1, fun r mem x hit other => ?_,
        out.2.2.2.1⟩, out.2.2.2.2⟩) sub fits cheap next
  rcases out.2.2.1 x hit (run.now.held r (List.mem_append_left _ mem) x other).live with own | own
  · exact (run.now.able r mem x other).2.2 own
  · obtain ⟨u, one, hit⟩ := own
    exact run.pool.away u (BestStore.coins_sub one) r (List.mem_append_left _ mem) x hit other

/-- `fetchInputUtxos` looks up the coins that a block spends. -/
theorem HoldCall.fetch {j : Nat} {p : Word} {vs vs' : List BtcLean.Block}
    (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (code : Linked G.p C.code m) (deep : C.deep ≤ depth) (sub : Covered [(q 4 + 8#64, 24)] f)
    (spill : Owned (reads G.p) (writes G.p) 8 (q 4 + 8#64, 24))
    (cache : Within S.I (H.b + 184#64, 8))
    (arg : q 3 = S.data (H.b + 184#64)) (place : q 0 = p) (settled : c.ahead = none)
    (block : c.blocks (q 1) B j) (view : c.view = some (p, vs))
    (passes : BlockPasses C.pow C.params (C.after vs') B) (fits : c.count + B.size ≤ T)
      (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 4 + 8#64, 24)] s t l W (c.count + B.size) depth
      (e - C.cost T) m fs (fun q _ => q 0 = 0#64) (fun _ _ => { c with inputs := some B })
      post) : Leads G.p G.lib ⟨0x7c83c0#64, q, o, m, fs⟩ post := by
  subst place
  exact run.grown lib coins (undo.fetch S q o m fs s.coins c B j vs vs' (run.ready (qs := []) sub
    (fun _ mem => nomatch mem) (by rw [run.regs.top]; region) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill cache arg run.coins settled block view
      passes code) sub fits cheap next

/-- `disconnectTransactions` removes the last block from the view. -/
theorem HoldCall.undo {p : Word} {vs : List BtcLean.Block}
    (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (code : Linked G.p C.code m) (deep : C.deep ≤ depth) (sub : Covered [(q 4 + 8#64, 56)] f)
    (spill : Owned (reads G.p) (writes G.p) 8 (q 4 + 8#64, 56))
    (one : q 3 = readLE S.start (H.b + 32#64) 8) (two : q 1 = readLE S.start (H.b + 40#64) 8)
    (place : q 0 = p) (settled : c.ahead = none) (block : c.blocks (q 7) B (vs.length + 1))
    (spent : c.spent (q 6, q 8) B) (view : c.view = some (p, B :: vs))
    (inputs : c.inputs = some B)
    (passes : BlockPasses C.pow C.params (C.after vs) B) (fits : c.count + B.size ≤ T)
      (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 4 + 8#64, 56)] s t l W (c.count + B.size) depth
      (e - C.cost T) m fs (fun q _ => q 0 = 0#64)
      (fun _ _ => { c with view := some (p, vs), inputs := none }) post) :
    Leads G.p G.lib ⟨0x7c76e0#64, q, o, m, fs⟩ post := by
  subst place
  exact run.grown lib coins (undo.undo S q o m fs s.coins c B vs (run.ready (qs := []) sub
    (fun _ mem => nomatch mem) (by rw [run.regs.top]; region) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill one two run.coins settled block spent view
      inputs passes code) sub fits cheap next

/-- `connectTransactions` adds the next block to the view. -/
theorem HoldCall.redo {p : Word} {vs : List BtcLean.Block}
    (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (code : Linked G.p C.code m) (deep : C.deep ≤ depth) (sub : Covered [(q 4 + 8#64, 24)] f)
    (spill : Owned (reads G.p) (writes G.p) 8 (q 4 + 8#64, 24)) (none : q 1 = 0#64)
    (place : q 0 = p) (settled : c.ahead = Option.none)
    (block : c.blocks (q 3) B (vs.length + 1)) (view : c.view = some (p, vs))
    (inputs : c.inputs = some B) (passes : BlockPasses C.pow C.params (C.after vs) B)
    (exist : C.exist (C.after vs) B) (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 4 + 8#64, 24)] s t l W (c.count + B.size) depth
      (e - C.cost T) m fs (fun q _ => q 0 = 0#64)
      (fun _ _ => { c with view := some (p, B :: vs), inputs := Option.none }) post) :
    Leads G.p G.lib ⟨0x7c73c0#64, q, o, m, fs⟩ post := by
  subst place
  exact run.grown lib coins (undo.redo S q o m fs s.coins c B vs (run.ready (qs := []) sub
    (fun _ mem => nomatch mem) (by rw [run.regs.top]; region) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill none run.coins settled block view inputs
      passes exist code) sub fits cheap next

end BtcLean.Impl.ISA.X86.Chain
