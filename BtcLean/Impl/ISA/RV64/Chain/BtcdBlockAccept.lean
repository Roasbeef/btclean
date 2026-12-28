import BtcLean.Impl.ISA.RV64.Chain.BlockStore
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinWhole
import BtcLean.Impl.ISA.RV64.Chain.HoldStart

/-!
  # btcd's maybeAcceptBlock on RV64

  Checked claims:
  * `leads_blockAccept`: the whole function. It refuses the block, or the block joins the index
    and the best chain is the first choice again. The premise `connects` says that
    checkConnectBlock accepts all blocks of the new chain if this chain has more work than the
    best one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {ms hs : List (Word × Nat)}
  {s : BestStore} {t b i v g w x w₁ w₂ : Word} {W : Word → Word} {c : CoinState}
  {depth k cost : Nat} {u : Nat → Word} {m : Memory} {B : BtcLean.Block} {bs : List BtcLean.Block}
  {bxs : List Word} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop}

/-- The function writes these ranges besides the storage of its arguments. -/
abbrev joinRanges (u : Nat → Word) (b i v x : Word) : List (Word × Nat) :=
  holdRanges i v [(u 2 + 8#64, 24), (b + 240#64, 16), (b + 124#64, 24), (x + 8#64, 64)]

set_option maxRecDepth 65536 in
/-- The function refuses the block, or the block joins the index. -/
theorem leads_blockAccept (libs : BestLibs G V C b g w) (given : BestGiven G V S b i v g w)
    (math : BigArithmetic G) (hashes : HashLibrary G) (globals : BtcdGlobals G S)
    (type : Constant S btcdRV64StoreClosureTypeBase btcdRV64StoreClosureType)
    (code : BestCode G C m) (code' : BlockContextCode G m)
    (whole : Linked G.p BtcdBlockRV64.image m) (deep : G.deep + 1464 ≤ depth)
    (deep' : C.deep + 952 ≤ depth)
    (ready : Ready G S u m (joinRanges u b i v x) (boxCells bxs ++ hs ++ ms ++ s.ranges)
      (depth + 136) cost)
    (able : ∀ r ∈ boxCells bxs ++ hs ++ ms ++ s.ranges, Able G S r)
    (spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (lock : Owned G.p.readable G.p.writable 4 (b + 124#64, 24))
    (cell : Owned G.p.readable G.p.writable 8 (x + 8#64, 64)) (off : Off G (v, 32))
    (state : BlocksAt G V C S m b i v s t c W f T ms k)
    (parent : KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
      (f (hashKey B.header.prevBlockHash)) bs)
    (context : ContextGiven G C S b (f (hashKey B.header.prevBlockHash)) (C.after bs).headers w₁ w₂
      good last)
    (word : readLE m (b + 240#64) 8 = w₁) (word' : readLE m (b + 248#64) 8 = w₂)
    (block : NewBlock G C S c.stored x bxs B) (lends : Lends G C S b x B)
    (store : BlockStore G x bxs hs ms s.ranges)
    (caches : List.Forall₂ (Caches G m hs) bxs B.txs.val) {j : Nat}
    (cells : BlockCells G S m hs x B j) (shown : Shown G.p.readable 1 (S.data x, 1))
    (first : ∀ h l, T B.header.hash = h :: l → h = B.header)
    (few : bs.length + 1 < 2 ^ 27) (few' : c.chain.length < 2 ^ 27)
    (taken : LockAt m (b + 124#64) 1#64 0xc0000000#64 0#64) (a₀ : u 10 = b) (a₁ : u 11 = x)
    (slow : BitVec.setWidth 64 (BitVec.setWidth 32 (u 12)) &&& 1#64 = 0#64)
    (connects : chainWork (C.after c.chain).headers < chainWork (C.after (B :: bs)).headers →
      Accepted C (B :: bs))
    (cheap : ∀ j ≤ c.count + 2 * B.size,
      joinCost G V C B c.count k s.dirty.card bs c.chain j ≤ cost) :
    Leads G.p G.lib ⟨btcdRV64BlockAcceptBase, u, m⟩ (Returned G ⟨btcdRV64BlockAcceptBase, u, m⟩
      (joinRanges u b i v x ++ (boxCells bxs ++ hs ++ ms ++ s.ranges)) cost
      (BlockAnswer G V C S m ([(x + 8#64, 64)] ++ (boxCells bxs ++ hs ++ ms ++ s.ranges)) b i v x
        s t c W f T ms k B bs good last)) := by
  have full : ∀ r ∈ boxCells bxs ++ hs ++ ms, Off G r := fun r mem =>
    (List.mem_append.mp mem).elim (fun mem => store.off r (.tail _ mem)) (state.off r)
  have far : ∀ r ∈ boxCells bxs ++ hs ++ ms, Away r s.ranges := fun r mem =>
    (List.mem_append.mp mem).elim (store.far' r) (state.far r)
  obtain ⟨sp, at_⟩ : ∃ sp, sp = u 2 - 136#64 := ⟨_, rfl⟩
  have top : u 2 = sp + 136#64 := by
    rw [at_, BitVec.sub_add_cancel]
  have eq : u 2 + 8#64 = sp + 144#64 := by
    rw [top, BitVec.add_assoc]
    rfl
  obtain ⟨run, grants⟩ := Ready.hold (gs := [(x + 8#64, 64)]) ready able (d := depth) (n := 136)
    le_rfl (by decide) at_ given.site off far full state.index state.coins
  have frame := ready.stack.owned (n := 136) (by omega) (by decide)
  rw [show u 2 - BitVec.ofNat 64 136 = sp from at_.symm] at frame
  have low : (readLE S.start (G.thread + 16#64) 8).toNat < (sp + 128#64).toNat := by
    rw [at_, show u 2 - 136#64 + 128#64 = u 2 + 18446744073709551608#64 by bv_omega]
    exact ready.stack.bound_below (n := 8) rfl (by omega)
  have thread := ready.thread
  have link := ready.link
  replace run := run.perm (f' := (x + 8#64, 64) ::
    [(sp, 136), (sp + 144#64, 24), (b + 240#64, 16), (b + 124#64, 24)]) (by
    rw [eq]
    exact (List.perm_append_singleton _ _).symm)
  have store' : JoinStore G S _ x bxs hs ms s.ranges := {
    grants := fun r mem => grants r (List.mem_append_left _ mem)
    kept := fun r mem => List.mem_append_right _ mem
    first := fun r mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_append_left _ (.head _)
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ mem))
    off := store.off _ (.head _)
    offs := state.off
    far := store.far
    far' := store.far'
    pairs := store.pairs
    away := store.away }
  exact leads_joinWhole (H := holdOpen u m cost b i v sp
    [(u 2 + 8#64, 24), (b + 240#64, 16), (b + 124#64, 24), (x + 8#64, 64)] [(x + 8#64, 64)]
    (boxCells bxs ++ hs ++ ms) s.ranges) libs given math hashes globals type code code' whole
    (by omega) (by omega) rfl run store' (fun r mem => grants r (List.mem_append_right _ mem))
    (fun r mem => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ mem)))
    frame (eq ▸ spill) lock cell state parent context word word' block lends caches cells shown
    first few few' taken a₀ a₁ slow low top rfl thread link connects cheap

end BtcLean.Impl.ISA.RV64.Chain
