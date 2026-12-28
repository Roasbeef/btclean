import BtcLean.Impl.ISA.RV64.Chain.BlocksAt
import BtcLean.Impl.ISA.RV64.Chain.HoldReads
import BtcLean.Impl.ISA.RV64.Chain.OrphanLibrary
import BtcLean.Impl.ISA.RV64.Chain.ProcessCode
import BtcLean.Impl.ISA.RV64.Chain.ProcessRun
import BtcLean.Impl.ISA.RV64.Chain.ProcessStore

/-!
  # The whole state between the parts of btcd's ProcessBlock

  Checked claims:
  * `BlocksAt.renew`: the blocks stay the same if only the storage of the coins changes.
  * `ProcessState.next`, `ProcessState.scratch`: the state behind a part that keeps the storage.
  * `ProcessLater.trans`: the parts follow each other.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function is running, and the memory has not changed since the last part. The index has the
`k` headers `T`, whose nodes are at `f`. The orphan pool has the blocks `P`. -/
structure ProcessState (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView) (S : Given)
    (H : HoldSite) (s : BestStore) (t : Word) (W : Word → Word) (c : CoinState) (depth e : Nat)
    (back x fl p : Word) (B : BtcLean.Block) (j : Nat) (bxs : List Word)
    (hs ms os : List (Word × Nat)) (f : List (BitVec 8) → Word) (T : Hash256 → List BlockHeader)
    (k : Nat) (P : Orphans) (q : Nat → Word) (m : Memory) : Prop where
  /-- The frame, the best chain and the block. -/
  run : ProcessRun G V C S H [] s t (C.after c.chain).headers W c depth e back x fl p B j q m
  /-- The memory at the start of the next part. -/
  base : H.base = m
  /-- The blocks. -/
  blocks : BlocksAt G V C S m H.b H.i H.v s t c W f T ms k
  /-- The storage. -/
  store : ProcessStore G S H x bxs hs ms os
  /-- The caches of the transactions. -/
  caches : List.Forall₂ (Caches G m hs) bxs B.txs.val
  /-- The orphan pool. -/
  pool : O.holds S m H.b os P
  /-- The code. -/
  code : ProcessCode G C O m

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {ks n cs hs hs' ms os : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word}
  {c : CoinState} {depth e e' k : Nat} {back x fl fl' p p' : Word} {B : BtcLean.Block} {j i : Nat}
  {bxs : List Word} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {P : Orphans}
  {q q' : Nat → Word} {m heap : Memory} {g : List (Word × Nat)} {o : State}

/-- The blocks stay the same if only the storage of the coins changes. -/
theorem BlocksAt.renew (state : BlocksAt G V C S H.base H.b H.i H.v s t c W f T ms k)
    (lib : IndexLibrary G V)
    (run : HoldRun G V C S H g n { s with coins := cs } t (C.after c.chain).headers W
      { c with count := i } depth e q m) (kept : ∀ r ∈ ms, r ∈ H.kept) :
    BlocksAt G V C S m H.b H.i H.v { s with coins := cs } t { c with count := i } W f T ms k :=
  { state with
    index := run.index
    coins := run.coins
    nodes := lib.nodes_same state.nodes fun r mem => run.quiet r (kept r mem)
    far := fun r mem u at_ => (run.pool.away u at_ r (List.mem_append_right _ (kept r mem))).symm }

/-- The state behind a part that keeps the storage. -/
theorem ProcessState.next
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m)
    (lib : IndexLibrary G V) (orphans : OrphanLibrary G O H.b)
    (run : ProcessRun G V C S H [] { s with coins := cs } t (C.after c.chain).headers W
      { c with count := i } depth e' back x fl' p' B j q' heap) (code' : ProcessCode G C O heap) :
    ProcessState G V C O S { H with base := heap } { s with coins := cs } t W
      { c with count := i } depth e' back x fl' p' B j bxs hs ms os f T k P q' heap := by
  obtain ⟨-, base, blocks, store, caches, pool, -⟩ := h
  subst base
  have kept {r : Word × Nat} (mem : r ∈ boxCells bxs ++ (hs ++ (ms ++ os))) :
      Same r H.base heap := run.run.quiet r (store.grants r mem).1
  exact ⟨{ run with run := ⟨{ run.run.toHoldState with quiet := fun _ _ _ _ => rfl },
      run.run.coins⟩ }, rfl,
    blocks.renew lib run.run fun r mem => (store.grants r (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ mem)))).1, store.rest run.run,
    caches_same caches (fun r mem => kept (List.mem_append_left _ mem)) (List.Subset.refl _)
      fun r mem => kept (List.mem_append_right _ (List.mem_append_left _ mem)),
    orphans.same pool fun r mem => kept (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ mem))), code'⟩

/-- The function writes local variables that it no longer needs. -/
theorem ProcessState.scratch
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (orphans : OrphanLibrary G O H.b)
    (stores : Changes (processScratch H.sp) m heap) (top : q' 2 = q 2)
    (thread : q' 27 = q 27) :
    ProcessState G V C O S { H with base := heap } s t W c depth e back x fl p B j bxs hs ms os f T
      k P q' heap := by
  refine h.next (cs := s.coins) (i := c.count) lib orphans (h.run.scratch lib coins stores top
    thread) (h.code.frozen (h.run.run.frozen stores ?_))
  delta processScratch processFrame
  region

/-- The rest may cost less. -/
theorem ProcessState.less
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m)
    (le : e' ≤ e) :
    ProcessState G V C O S H s t W c depth e' back x fl p B j bxs hs ms os f T k P q m :=
  { h with run := h.run.less le }

/-- The rest of the run may use the state. -/
theorem ProcessState.go {pc : Word} {post : State → Prop}
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m)
    (rest : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m →
      Leads G.p G.lib ⟨pc, q, m⟩ post) : Leads G.p G.lib ⟨pc, q, m⟩ post := rest h

/-- A part of the function ends in the state `o`. The storage of the coins and the stored hashes
can be different, and the coin cache can have fewer coins. -/
def ProcessLater (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView) (S : Given)
    (H : HoldSite) (s : BestStore) (t : Word) (W : Word → Word) (c : CoinState) (depth e : Nat)
    (back x fl p : Word) (B : BtcLean.Block) (j : Nat) (bxs : List Word)
    (ms os : List (Word × Nat)) (f : List (BitVec 8) → Word) (T : Hash256 → List BlockHeader)
    (k : Nat) (P : Orphans) (o : State) : Prop :=
  ∃ ks cs i hs, i ≤ c.count ∧ ProcessState G V C O S { H with kept := ks, base := o.mem }
    { s with coins := cs } t W { c with count := i } depth e back x fl p B j bxs hs ms os f T k P
    o.regs o.mem

/-- The state is a possible end of a part. -/
theorem ProcessState.later
    (h : ProcessState G V C O S { H with kept := ks, base := o.mem } { s with coins := cs } t W
      { c with count := i } depth e back x fl p B j bxs hs ms os f T k P o.regs o.mem)
    (le : i ≤ c.count) (le' : e' ≤ e) :
    ProcessLater G V C O S H s t W c depth e' back x fl p B j bxs ms os f T k P o :=
  ⟨ks, cs, i, hs, le, h.less le'⟩

/-- The parts follow each other. -/
theorem ProcessLater.trans (le : i ≤ c.count)
    (h : ProcessLater G V C O S { H with kept := ks, base := heap } { s with coins := cs } t W
      { c with count := i } depth e back x fl p B j bxs ms os f T k P o) :
    ProcessLater G V C O S H s t W c depth e back x fl p B j bxs ms os f T k P o := by
  obtain ⟨ks', cs', i', hs', le', state⟩ := h
  exact ⟨ks', cs', i', hs', le'.trans le, state⟩

end BtcLean.Impl.ISA.RV64.Chain
