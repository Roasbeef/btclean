import BtcLean.Impl.ISA.RV64.Chain.HoldRun
import BtcLean.Impl.ISA.RV64.Chain.UndoLibrary

/-!
  # Calls in a reorganization that load a block or change the view

  The number `T` bounds the size of the coins and of the view during the whole function, so
  each call has the same cost.

  Checked claims:
  * `HoldRun.grown`: a call may change the coins. It has a fixed cost.
  * `HoldRun.beside`: an object that is not on the stack does not meet the frame.
  * `HoldRun.lasting`: such an object stays in use if the function writes its own ranges.
  * `HoldRun.load`: the database loads a block.
  * `HoldRun.spent`: it loads the coins that a block has spent.
  * `HoldRun.hash`: the method `Hash` returns the hash of a block.
  * `HoldRun.fetch`: `fetchInputUtxos` looks up the coins that a block spends.
  * `HoldRun.undo`: `disconnectTransactions` removes a block from the view.
  * `HoldRun.redo`: `connectTransactions` adds a block to the view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f f' n n' rs : List (Word × Nat)} {s : BestStore} {t pc g : Word} {l : List BlockHeader}
  {W : Word → Word} {c c' : CoinState} {depth e k N T : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {out : (Nat → Word) → Memory → Prop} {B : BtcLean.Block}

/-- The function goes on behind a call that writes the ranges `rs` and may move the coins. -/
abbrev HoldTurns (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (f n rs : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (N depth e : Nat) (m : Memory) (at_ : Word)
    (out : (Nat → Word) → Memory → Prop) (c : (Nat → Word) → Memory → CoinState)
    (post : State → Prop) : Prop :=
  ∀ cs k q heap, k ≤ N ∧ out q heap →
    HoldRun G V C S H f n { s with coins := cs } t l W { c q heap with count := k } depth e q heap →
    Spares f rs m heap → Frozen G.p m heap → Leads G.p G.lib ⟨at_, q, heap⟩ post

/-- A call may change the coins and some ranges of the function. Its cost has a bound. -/
theorem HoldRun.grown {out' : (Nat → Word) → Memory → CoinState}
    (h : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ (rs ++ s.coins) (C.cost N)
      fun q' heap => out q' heap ∧ Coins G C S H.b s.coins N m heap (out' q' heap)))
    (sub : Covered rs f) (fits : N ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n rs s t l W N depth (e - C.cost T) m (q 1) out out' post) :
    Leads G.p G.lib ⟨pc, q, m⟩ post :=
  have le := coins.mono fits
  h.turn lib call sub (le.trans cheap) fun cs k q heap out run spares frozen =>
    next cs k q heap out (run.less (List.Sublist.refl _) (fun r mem => ⟨r, mem, .refl⟩)
      (Nat.sub_le_sub_left le _)) spares frozen

/-- The coins are ranges that the program may write. -/
theorem HoldRun.able (h : HoldRun G V C S H f n s t l W c depth e q m) :
    ∀ r ∈ s.coins, Able G S r := fun r mem => h.pool.able r (BestStore.coins_sub mem)

/-- An object that is not on the stack does not meet the frame. -/
theorem HoldRun.beside (h : HoldRun G V C S H f n s t l W c depth e q m) {r : Word × Nat}
    {k : Nat} (last : Lasting G m r) (high : H.sp.toNat + k ≤ G.top) : Apart r (H.sp, k) :=
  fun x hit other => by
    have low := h.now.stack.low
    have := G.top_le
    have at_ : (x - H.sp).toNat < k := other
    have := (last x hit).2.2
    have := H.sp.isLt
    have := x.isLt
    rw [BitVec.toNat_sub] at at_
    omega

/-- The function can write its own ranges. An object stays in use. -/
theorem HoldRun.lasting (h : HoldRun G V C S H f n s t l W c depth e q m) {m' : Memory}
    {r : Word × Nat} (last : Lasting G m r) (stores : Changes f m m') : Lasting G m' r :=
  last.grown fun x => by
    rw [live_same (S := S) (fun u mem => h.now.able u (.tail _ (.tail _ (.tail _ mem)))) stores]
    exact id

/-- The database loads the block of a node. The closure at X11 stores the pointer. -/
theorem HoldRun.load {x y : Word} {a : List BlockHeader}
    (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (code : Linked G.p C.code m) (site : StoreSite G S H.b g) (deep : C.deep ≤ depth)
    (sub : Covered [(q 2 + 8#64, 16), (x, 8)] f) (use : Covered [(q 11, 24)] f)
    (separate : Separate [(q 2 + 8#64, 16), (x, 8)] [(q 11, 24)])
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 16))
    (cell : Owned G.p.readable G.p.writable 8 (x, 8))
    (object : Shown G.p.readable 8 (q 11, 24))
    (arg : q 10 = readLE S.start (H.b + 40#64) 8)
    (closure : readLE m (q 11) 8 = 0x2e0d60#64 ∨ readLE m (q 11) 8 = 0x2e0c60#64)
    (one : readLE m (q 11 + 8#64) 8 = x) (two : readLE m (q 11 + 16#64) 8 = y)
    (chain : ChainAt G S y (B.header :: a)) (known : c.stored B.header.hash = some B)
    (link : (q 1).toNat % 2 = 0) (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 2 + 8#64, 16), (x, 8)] s t l W (c.count + B.size) depth
      (e - C.cost T) m (q 1) (fun q _ => q 10 = 0#64) (fun _ heap => { c with
        blocks := fun y B' n' => c.blocks y B' n' ∨
          y = readLE heap x 8 ∧ B' = B ∧ n' = a.length }) post) :
    Leads G.p G.lib ⟨g, q, m⟩ post :=
  run.grown lib coins (undo.load S q m x y s.coins c B a
    (run.ready link sub use deep ((coins.mono fits).trans cheap) separate) run.able spill cell site
    arg object closure one two chain run.coins known code) sub fits cheap next

/-- The database loads the coins that a block of the best chain has spent. -/
theorem HoldRun.spent {x y z : Word} {j : Nat}
    (run : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (code : Linked G.p C.code m) (site : StoreSite G S H.b g) (deep : C.deep ≤ depth)
    (sub : Covered [(q 2 + 8#64, 16), (y, 24), (z, 16)] f) (use : Covered [(q 11, 32), (x, 8)] f)
    (separate : Separate [(q 2 + 8#64, 16), (y, 24), (z, 16)] [(q 11, 32), (x, 8)])
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 16))
    (cell : Owned G.p.readable G.p.writable 8 (y, 24))
    (cell' : Owned G.p.readable G.p.writable 8 (z, 16))
    (object : Shown G.p.readable 8 (q 11, 32)) (object' : Shown G.p.readable 8 (x, 8))
    (arg : q 10 = readLE S.start (H.b + 40#64) 8) (closure : readLE m (q 11) 8 = 0x2e0cd0#64)
    (one : readLE m (q 11 + 8#64) 8 = y) (two : readLE m (q 11 + 16#64) 8 = z)
    (three : readLE m (q 11 + 24#64) 8 = x) (block : c.blocks (readLE m x 8) B j)
    (mem : B ∈ c.chain) (link : (q 1).toNat % 2 = 0) (fits : c.count + B.size ≤ T)
    (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 2 + 8#64, 16), (y, 24), (z, 16)] s t l W
      (c.count + B.size) depth (e - C.cost T) m (q 1) (fun q _ => q 10 = 0#64)
      (fun _ heap => { c with spent := fun w B' => c.spent w B' ∨
        w = (readLE heap y 8, readLE heap (y + 8#64) 8) ∧ B' = B }) post) :
    Leads G.p G.lib ⟨g, q, m⟩ post :=
  run.grown lib coins (undo.spent S q m x y z s.coins c B j
    (run.ready link sub use deep ((coins.mono fits).trans cheap) separate) run.able spill cell cell'
    site arg object closure one two three object' run.coins block mem code) sub fits cheap next

/-- The method `Hash` returns the address of the hash of a block. -/
theorem HoldRun.hash {j : Nat} (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (code : Linked G.p C.code m) (deep : C.deep ≤ depth) (sub : Covered [(q 2 + 8#64, 8)] f)
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 8)) (block : c.blocks (q 10) B j)
    (link : (q 1).toNat % 2 = 0) (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 2 + 8#64, 8)] s t l W (c.count + B.size) depth
      (e - C.cost T) m (q 1) (fun q heap => Shown G.p.readable 1 (q 10, 32) ∧
        Lasting G heap (q 10, 32) ∧ Away (q 10, 32) (holdRanges H.i H.v f) ∧
        ∀ k (lt : k < B.header.hash.bytes.length),
          heap (q 10 + BitVec.ofNat 64 k) = B.header.hash.bytes[k].toBitVec) (fun _ _ => c) post) :
    Leads G.p G.lib ⟨0x2b9910#64, q, m⟩ post := by
  refine run.grown lib coins ((undo.hash S q m s.coins c B j (run.ready (qs := []) link sub
    (fun _ mem => nomatch mem) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill run.coins block code).mono
      fun _ h => h.imp fun _ _ out => ⟨⟨out.1, out.2.1, fun r mem x hit other => ?_,
        out.2.2.2.1⟩, out.2.2.2.2⟩) sub fits cheap next
  rcases out.2.2.1 x hit (run.now.held r (List.mem_append_left _ mem) x other).live with own | own
  · exact (run.now.able r mem x other).2.2 own
  · obtain ⟨u, one, hit⟩ := own
    exact run.pool.away u (BestStore.coins_sub one) r (List.mem_append_left _ mem) x hit other

/-- `fetchInputUtxos` looks up the coins that a block spends. -/
theorem HoldRun.fetch {j : Nat} {p : Word} {vs vs' : List BtcLean.Block}
    (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (code : Linked G.p C.code m) (deep : C.deep ≤ depth) (sub : Covered [(q 2 + 8#64, 24)] f)
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 24))
    (cache : Within S.I (H.b + 184#64, 8))
    (arg : q 11 = S.data (H.b + 184#64)) (place : q 10 = p) (settled : c.ahead = none)
    (block : c.blocks (q 12) B j) (view : c.view = some (p, vs))
    (passes : BlockPasses C.pow C.params (C.after vs') B)
    (link : (q 1).toNat % 2 = 0) (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 2 + 8#64, 24)] s t l W (c.count + B.size) depth
      (e - C.cost T) m (q 1) (fun q _ => q 10 = 0#64) (fun _ _ => { c with inputs := some B })
      post) : Leads G.p G.lib ⟨0x2f8c90#64, q, m⟩ post := by
  subst place
  exact run.grown lib coins (undo.fetch S q m s.coins c B j vs vs' (run.ready (qs := []) link sub
    (fun _ mem => nomatch mem) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill cache arg run.coins settled block view
      passes code) sub fits cheap next

/-- `disconnectTransactions` removes the last block from the view. -/
theorem HoldRun.undo {p : Word} {vs : List BtcLean.Block}
    (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (code : Linked G.p C.code m) (deep : C.deep ≤ depth) (sub : Covered [(q 2 + 8#64, 56)] f)
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 56))
    (one : q 11 = readLE S.start (H.b + 32#64) 8) (two : q 12 = readLE S.start (H.b + 40#64) 8)
    (place : q 10 = p) (settled : c.ahead = none) (block : c.blocks (q 13) B (vs.length + 1))
    (spent : c.spent (q 14, q 15) B) (view : c.view = some (p, B :: vs))
    (inputs : c.inputs = some B)
    (passes : BlockPasses C.pow C.params (C.after vs) B)
    (link : (q 1).toNat % 2 = 0) (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 2 + 8#64, 56)] s t l W (c.count + B.size) depth
      (e - C.cost T) m (q 1) (fun q _ => q 10 = 0#64)
      (fun _ _ => { c with view := some (p, vs), inputs := none }) post) :
    Leads G.p G.lib ⟨0x2f8268#64, q, m⟩ post := by
  subst place
  exact run.grown lib coins (undo.undo S q m s.coins c B vs (run.ready (qs := []) link sub
    (fun _ mem => nomatch mem) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill one two run.coins settled block spent view
      inputs passes code) sub fits cheap next

/-- `connectTransactions` adds the next block to the view. -/
theorem HoldRun.redo {p : Word} {vs : List BtcLean.Block}
    (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (code : Linked G.p C.code m) (deep : C.deep ≤ depth) (sub : Covered [(q 2 + 8#64, 24)] f)
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 24)) (none : q 12 = 0#64)
    (place : q 10 = p) (settled : c.ahead = Option.none)
    (block : c.blocks (q 11) B (vs.length + 1)) (view : c.view = some (p, vs))
    (inputs : c.inputs = some B) (passes : BlockPasses C.pow C.params (C.after vs) B)
    (exist : C.exist (C.after vs) B)
    (link : (q 1).toNat % 2 = 0) (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 2 + 8#64, 24)] s t l W (c.count + B.size) depth
      (e - C.cost T) m (q 1) (fun q _ => q 10 = 0#64)
      (fun _ _ => { c with view := some (p, B :: vs), inputs := Option.none }) post) :
    Leads G.p G.lib ⟨0x2f7f60#64, q, m⟩ post := by
  subst place
  exact run.grown lib coins (undo.redo S q m s.coins c B vs (run.ready (qs := []) link sub
    (fun _ mem => nomatch mem) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill none run.coins settled block view inputs
      passes exist code) sub fits cheap next

end BtcLean.Impl.ISA.RV64.Chain
