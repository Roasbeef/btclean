import BtcLean.Impl.ISA.RV64.Chain.BlockAnswer
import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessBody
import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessReturn
import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessStart
import BtcLean.Impl.ISA.RV64.Chain.ProcessAnswer
import BtcLean.Impl.ISA.RV64.Chain.ProcessBegin

/-!
  # btcd's ProcessBlock on RV64

  Checked claims:
  * `leads_processBlock`: the whole function, if no orphan waits for the block. It refuses the
    block, adds it to the orphan pool or gives it to the database, and the best chain is the first
    choice again.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus.Pow
open BtcLean.Consensus
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S S' : Given}
  {hs ms os ks N : List (Word × Nat)} {s : BestStore} {t b i v x d g w sp fl : Word}
  {W : Word → Word} {c : CoinState} {depth k most cost j n : Nat} {u q : Nat → Word}
  {m heap : Memory} {H' : HoldSite} {B : BtcLean.Block} {bxs : List Word}
  {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {P : Orphans} {Z : SetView}
  {times : Nat → Prop} {behind : List BtcLean.Block → Prop} {o : State}

/-- The flags of the function do not skip any check. -/
private theorem flags_low (a : Word) (h : a &&& 3#64 = 0#64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 a) &&& 1#64 = 0#64 ∧
      BitVec.setWidth 64 (BitVec.setWidth 32 a) &&& 2#64 = 0#64 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- The function returns from each of its exits. The rest of the function started with the
inputs `S'`, which have the objects `N` in addition. -/
private theorem leads_processClose (libs : ProcessLibs G V C O b g w) (deep : G.deep + 512 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 216))
    (lock : Owned G.p.readable G.p.writable 4 (b + 124#64, 24)) (link : (u 1).toNat % 2 = 0)
    (top : u 2 = sp + 216#64) (thread : u 27 = G.thread)
    (next : HoldNext G (processOpen u m cost b i v x sp ks s.ranges) H'.entry H'.old)
    (inputs : NewInputs G m S S' N) (same : H'.b = b ∧ H'.i = i ∧ H'.v = v ∧ H'.sp = sp)
    (live : ∀ a, G.heap.live m a → G.heap.live H'.entry.mem a)
    (ends : ProcessEnds G V C O S' H' times c depth (u 1) x fl T P B behind o) :
    Leads G.p G.lib o (Returned G ⟨btcdRV64BlockProcessBase, u, m⟩
      (joinRanges u b i v x ++ (ks ++ s.ranges)) cost
      (ProcessAnswer G V C O S m ([(x + 8#64, 64)] ++ (ks ++ s.ranges)) b i v x times c T P B
        behind)) := by
  obtain ⟨hb, hi, hv, hsp⟩ := same
  obtain ⟨a, S₂, N', A, old, ks', s', t', W', c', ms', os', f', T', k', P', at_, inputs', next',
    stop, out⟩ := ends
  have lib := libs.best.index
  have coins := libs.best.coins
  obtain ⟨pc, q, heap⟩ := o
  dsimp only at at_ stop out
  subst at_
  rw [hb, hi, hv, hsp] at stop
  rw [hsp] at out
  have code := stop.code
  refine (leads_processReturn a lib coins code.best.locks code.block (process_exits code.block)
    deep stop.run frame lock stop.slots link stop.taken rfl rfl rfl rfl).mono
    fun o₂ ⟨back, up, gor, r₀, r₁, r₂, r₃, free, q', run⟩ => ?_
  have all : NewInputs G m S S₂ (N ++ N') := inputs.trans inputs' live
  have kept {r : Word × Nat} (mem : r ∈ ms' ++ os') : r ∈ ks' := (stop.grants r mem).1
  have blocks := BlocksAt.held (o := o₂) stop.blocks lib run fun r mem =>
    kept (List.mem_append_left _ mem)
  have pool : O.holds S₂ o₂.mem b os' P' := libs.orphans.same stop.pool fun r mem =>
    run.quiet r (kept (List.mem_append_right _ mem))
  have more := all.last run.now.world.still
  have ready : u 2 = A.base := by
    rw [next'.base]
    exact next.base.symm
  have fresh : ∀ r ∈ ms' ++ os' ++ s'.ranges,
      Fresh G m o₂.mem ([(x + 8#64, 64)] ++ (ks ++ s.ranges)) r := fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact Fresh.later (next.fresh r heap (next'.fresh r heap (stop.first r mem)))
        (run.now.held r (List.mem_append_right _ (kept mem))) .refl
    · exact next.fresh r o₂.mem (next'.fresh r o₂.mem (run.fresh r mem))
  refine next.ends _ u _ o₂ rfl (next'.ends _ u _ o₂ next.base.symm
    (HoldRun.returned (o := o₂) run back (up.trans top.symm) (gor.trans thread.symm) ready ?_))
  refine ⟨free, N ++ N', s', t', c', W', f', T', ms', os', k', P', all.fresh run.now.world, fresh,
    all.more.trans more, blocks.lift coins more, libs.orphans.extend pool more, ?_⟩
  rw [r₁, r₂]
  exact out

set_option maxRecDepth 65536 in
/-- The function refuses the block, adds it to the orphan pool or gives it to the database. -/
theorem leads_processBlock (libs : ProcessLibs G V C O b g w)
    (given : ProcessGiven G V C S b i v d g w Z times) (math : BigArithmetic G)
    (code : ProcessCode G C O m) (deep : G.deep + 1600 ≤ depth) (deep' : C.deep + 1088 ≤ depth)
    (deepO : O.deep ≤ depth)
    (ready : Ready G S u m (joinRanges u b i v x)
      (boxCells bxs ++ (hs ++ (ms ++ os)) ++ s.ranges) (depth + 216) cost)
    (able : ∀ r ∈ boxCells bxs ++ (hs ++ (ms ++ os)) ++ s.ranges, Able G S r)
    (spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (lock : Owned G.p.readable G.p.writable 4 (b + 124#64, 24)) (off : Off G (v, 32))
    (state : BlocksAt G V C S m b i v s t c W f T ms k) (pool : O.holds S m b os P)
    (store : BlockStore G x bxs hs ms s.ranges) (offs : ∀ r ∈ os, Off G r)
    (clear : ∀ r ∈ os, Away r s.ranges)
    (beside : ∀ r ∈ boxCells bxs ++ hs ++ ms, Away r os) (box : BlockBoxAt G S x B)
    (boxes : ∀ n < B.txs.val.length,
      bxs[n]? = some (S.data (S.data (x + 72#64) + BitVec.ofNat 64 (8 * n))))
    (cells : BlockCells G S m [] x B j) (caches : List.Forall₂ (Caches G m hs) bxs B.txs.val)
    (small : B.size < 2 ^ 31) (shown : Shown G.p.readable 1 (S.data x, 1))
    (lends : ∀ S', Extends S S' → Lends G C S' b x B)
    (first : ∀ h l, T B.header.hash = h :: l → h = B.header)
    (context : ∀ bs, KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
        (f (hashKey B.header.prevBlockHash)) bs →
      ContextGiven G C S b (f (hashKey B.header.prevBlockHash)) (C.after bs).headers 0#64 0#64
        (fun _ _ => true) (· = .none) ∧ bs.length + 1 < 2 ^ 27)
    (few : c.chain.length < 2 ^ 27)
    (none : ∀ K' y B', P K' = some (y, B') → B'.header.prevBlockHash ≠ B.header.hash)
    (free : LockAt m (b + 124#64) 0#64 0#64 0#64) (a₀ : u 10 = b) (a₁ : u 11 = x)
    (flags : u 12 &&& 3#64 = 0#64) (link : (u 1).toNat % 2 = 0) (thread : u 27 = G.thread)
    (fits : c.count ≤ n)
    (connects : ∀ bs, KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
        (f (hashKey B.header.prevBlockHash)) bs →
      chainWork (C.after c.chain).headers < chainWork (C.after (B :: bs)).headers →
        Accepted C (B :: bs))
    (cost_le : ∀ i' ≤ c.count, ∀ j' ≤ c.count + 2 * B.size, ∀ bs : List BtcLean.Block,
      KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
        (f (hashKey B.header.prevBlockHash)) bs →
      joinCost G V C B i' k s.dirty.card bs c.chain j' ≤ most)
    (cheap : 16 * G.fee + 2 * C.cost n + sanityCost G Z B.txs.val + most + O.cost ≤ cost) :
    Leads G.p G.lib ⟨btcdRV64BlockProcessBase, u, m⟩
      (Returned G ⟨btcdRV64BlockProcessBase, u, m⟩
        (joinRanges u b i v x ++ (boxCells bxs ++ (hs ++ (ms ++ os)) ++ s.ranges)) cost
        (ProcessAnswer G V C O S m
          ([(x + 8#64, 64)] ++ (boxCells bxs ++ (hs ++ (ms ++ os)) ++ s.ranges)) b i v x times c T P
          B fun bs => KnownAt G C S s.status c.stored (f (hashKey (firstHash C)))
            (f (hashKey B.header.prevBlockHash)) bs)) := by
  have lib := libs.best.index
  have coins := libs.best.coins
  obtain ⟨sp, at_⟩ : ∃ sp, sp = u 2 - 216#64 := ⟨_, rfl⟩
  have top : u 2 = sp + 216#64 := by rw [at_, BitVec.sub_add_cancel]
  have eq : u 2 + 8#64 = sp + 224#64 := by
    rw [top, BitVec.add_assoc]
    rfl
  have far : ∀ r ∈ boxCells bxs ++ (hs ++ (ms ++ os)), Away r s.ranges := fun r mem => by
    simp only [List.mem_append] at mem
    rcases mem with mem | mem | mem | mem
    · exact store.far' r (List.mem_append_left _ mem)
    · exact store.far' r (List.mem_append_right _ mem)
    · exact state.far r mem
    · exact clear r mem
  have outside : ∀ r ∈ boxCells bxs ++ (hs ++ (ms ++ os)), Off G r := fun r mem => by
    simp only [List.mem_append] at mem
    rcases mem with mem | mem | mem | mem
    · exact store.off r (.tail _ (List.mem_append_left _ mem))
    · exact store.off r (.tail _ (List.mem_append_right _ mem))
    · exact state.off r mem
    · exact offs r mem
  refine (leads_processStart libs given code (by omega) ready able spill lock off far outside
    state.index state.coins box cells shown free a₀ a₁ thread (by omega) at_).bind fun o ⟨at_pc,
    S', N, H', e, enough, start, code'⟩ => ?_
  obtain ⟨pc, q, heap⟩ := o
  dsimp only at at_pc start code'
  subst at_pc
  obtain ⟨hb, hi, hv, hsp⟩ := start.same
  have more := start.inputs.more
  have frame := ready.stack.owned (n := 216) (by omega) (by decide)
  rw [show u 2 - BitVec.ofNat 64 216 = sp from at_.symm] at frame
  have begin := ProcessState.begin (S := S') (hs := hs) (ms := ms) (os := os) (bxs := bxs) (m₀ := m)
    (P := P) (f := f) (T := T) (k := k) start.run start.base lib (by rw [hb]; exact libs.orphans)
    start.slots start.taken start.cells
    (by rw [hb, hi, hv]; exact state.lift coins more) start.grants start.old start.held
    start.quiet (store.off _ (.head _)) store.pairs
    (fun r mem u' one => (List.mem_append.mp one).elim (store.away r mem u') fun one =>
      (List.mem_append.mp one).elim (store.far r (List.mem_append_left _ mem) u')
        (beside r (List.mem_append_left _ (List.mem_append_left _ mem)) u'))
    (fun r mem u' one => (List.mem_append.mp one).elim
      (store.far r (List.mem_append_right _ mem) u')
      (beside r (List.mem_append_left _ (List.mem_append_right _ mem)) u'))
    (fun r mem => beside r (List.mem_append_right _ mem)) caches
    (by rw [hb]; exact libs.orphans.extend pool more) code'
  have libs' : ProcessLibs G V C O H'.b g w := by rw [hb]; exact libs
  have given' : ProcessGiven G V C S' H'.b H'.i H'.v d g w Z times := by
    rw [hb, hi, hv]
    exact given.more more
  have old {bs : List BtcLean.Block} (known : KnownAt G C S' s.status c.stored
      (f (hashKey (firstHash C))) (f (hashKey B.header.prevBlockHash)) bs) :=
    state.tree.less more known
  have guard := ready.world.guard_in
  have null (known : ¬S.I 0#64) : ¬S'.I 0#64 := fun own => by
    rcases start.inputs.only _ own with own | ⟨r, mem, hit⟩
    · exact known own
    · exact (start.inputs.new r mem _ hit).2.2 (G.heap.nil m)
  have body := leads_processBody (behind := fun bs => KnownAt G C S s.status c.stored
      (f (hashKey (firstHash C))) (f (hashKey B.header.prevBlockHash)) bs) (N := n) (cost := most)
    begin libs' given' math deep deep' deepO (hsp ▸ frame) (hsp ▸ eq ▸ spill)
    (by rw [hb]; exact lock) (more.listed box) (fun i' lt => by
      rw [show S'.data (x + 72#64) = S.data (x + 72#64) from
        more.data (box.own'.part (by region)), boxes i' lt, more.data (box.txs.at_ lt).2.1])
    small (by rw [hb]; exact lends S' more) (by rw [more.data box.own]; exact shown) rfl start.text
    first (fun bs known => by
      rw [hb]
      have given := context bs (old known)
      exact ⟨given.1.more more guard (null given.1.null), given.2⟩)
    (fun bs known => old known) few (flags_low _ flags).1 (flags_low _ flags).2 none fits
    (fun i' one j' two bs known => cost_le i' one j' two bs (old known)) (by omega)
  refine body.bind fun o ends => ?_
  exact leads_processClose libs (by omega) frame lock link top thread start.next start.inputs
    start.same start.live ends

end BtcLean.Impl.ISA.RV64.Chain
