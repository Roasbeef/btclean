import BtcLean.Impl.ISA.RV64.Chain.BtcdProcessErrors
import BtcLean.Impl.ISA.RV64.Chain.ProcessState

/-!
  # The state before btcd's ProcessBlock returns

  Checked claims:
  * `ProcessState.stop`: the function can return.
  * `ProcessStop.next`, `ProcessStop.scratch`: the state behind a call and behind writes to the
    frame.
  * `ProcessFails.trans`: a later part can refuse the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function has the lock and is about to return. It has not changed the memory since
`H.base`. -/
structure ProcessStop (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView) (S : Given)
    (H : HoldSite) (s : BestStore) (t : Word) (W : Word → Word) (c : CoinState) (depth e : Nat)
    (back x fl : Word) (ms os : List (Word × Nat)) (f : List (BitVec 8) → Word)
    (T : Hash256 → List BlockHeader) (k : Nat) (P : Orphans) (q : Nat → Word) (m : Memory) :
    Prop where
  /-- The frame and the best chain. -/
  run : HoldRun G V C S H (processFrame H) [] s t (C.after c.chain).headers W c depth e q m
  /-- The local variables. -/
  slots : ProcessSlots H.sp back H.b x fl m
  /-- The function has the lock. -/
  taken : LockAt m (H.b + 124#64) 1#64 0xc0000000#64 0#64
  /-- The blocks. -/
  blocks : BlocksAt G V C S m H.b H.i H.v s t c W f T ms k
  /-- The function may write the storage of the map and of the orphan pool. -/
  grants : Grants G S H (ms ++ os)
  /-- It has got this storage from its caller, or the storage is new. -/
  first : ∀ r ∈ ms ++ os, Fresh G H.entry.mem m H.old r
  /-- The map of the index does not meet the orphan pool. -/
  apart : ∀ r ∈ ms, Away r os
  /-- The orphan pool. -/
  pool : O.holds S m H.b os P
  /-- The code. -/
  code : ProcessCode G C O m

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {S : Given} {H : HoldSite}
  {ks cs hs ms os rs : List (Word × Nat)} {s : BestStore} {t : Word} {W : Word → Word}
  {c : CoinState} {depth e e' k : Nat} {back x fl p : Word} {B : BtcLean.Block} {j i : Nat}
  {bxs : List Word} {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {P : Orphans}
  {q q' : Nat → Word} {m heap : Memory} {o : State}

/-- The function can return. -/
theorem ProcessState.stop
    (h : ProcessState G V C O S H s t W c depth e back x fl p B j bxs hs ms os f T k P q m) :
    ProcessStop G V C O S H s t W c depth 0 back x fl ms os f T k P q m := by
  obtain ⟨run, rfl, blocks, store, -, pool, code⟩ := h
  have mem {r : Word × Nat} (mem : r ∈ ms ++ os) : r ∈ boxCells bxs ++ (hs ++ (ms ++ os)) :=
    List.mem_append_right _ (List.mem_append_right _ mem)
  exact ⟨run.run.less (List.sublist_cons_self _ _) (fun r mem => ⟨r, mem, .refl⟩) (Nat.zero_le _),
    run.slots, run.taken, blocks, fun r one => store.grants r (mem one),
    fun r one => store.first r (mem one), store.apart, pool, code⟩

/-- The state behind a call that writes the arguments, the coins and local variables that the
function no longer needs. -/
theorem ProcessStop.next
    (h : ProcessStop G V C O S H s t W c depth e back x fl ms os f T k P q m)
    (lib : IndexLibrary G V) (orphans : OrphanLibrary G O H.b)
    (run : HoldRun G V C S { H with base := m } (processFrame H) [] { s with coins := cs } t
      (C.after c.chain).headers W { c with count := i } depth e' q' heap)
    (sub : Covered rs (processScratch H.sp)) (spares : Spares (processFrame H) rs m heap)
    (code' : ProcessCode G C O heap) :
    ProcessStop G V C O S { H with base := heap } { s with coins := cs } t W
      { c with count := i } depth e' back x fl ms os f T k P q' heap := by
  obtain ⟨before, slots, taken, blocks, grants, first, apart', pool, -⟩ := h
  have kept {r : Word × Nat} (mem : r ∈ ms ++ os) : Same r m heap :=
    run.quiet r (grants r mem).1
  replace spares : Spares (processFrame H) (processScratch H.sp) m heap :=
    fun r mem y hit off => spares r mem y hit (outside_iff.mpr fun u one other => by
      obtain ⟨v, at_, part⟩ := sub u one
      exact outside_iff.mp off v at_ (part y other))
  have blocks' := BlocksAt.renew (H := { H with base := m }) blocks lib run fun r mem =>
    (grants r (List.mem_append_left _ mem)).1
  have fresh : ∀ r ∈ ms ++ os, Fresh G H.entry.mem heap H.old r := fun r mem =>
    Fresh.later (first r mem) (run.now.held r (List.mem_append_right _ (grants r mem).1)) .refl
  hold_facts
  exact ⟨⟨{ run.toHoldState with quiet := fun _ _ _ _ => rfl }, run.coins⟩,
    slots.same (by region) (by region) (by region) (by region) (by region),
    taken.same (by region), blocks',
    grants, fresh, apart', orphans.same pool fun r mem => kept (List.mem_append_right _ mem),
    code'⟩

/-- The function writes such variables itself. -/
theorem ProcessStop.scratch
    (h : ProcessStop G V C O S H s t W c depth e back x fl ms os f T k P q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (orphans : OrphanLibrary G O H.b)
    (stores : Changes (processScratch H.sp) m heap) (top : q' 2 = q 2) (thread : q' 27 = q 27) :
    ProcessStop G V C O S { H with base := heap } s t W c depth e back x fl ms os f T k P q'
      heap := by
  have run : HoldRun G V C S { H with base := m } (processFrame H) [] s t
      (C.after c.chain).headers W c depth e q m :=
    ⟨{ h.run.toHoldState with quiet := fun _ _ _ _ => rfl }, h.run.coins⟩
  have sub : Covered (processScratch H.sp) (processFrame H) := by
    delta processScratch processFrame
    region
  exact h.next (cs := s.coins) (i := c.count) lib orphans (run.scratch lib coins
    (Changes.parts stores sub) top thread) (fun r mem => ⟨r, mem, .refl⟩)
      (fun _ _ y _ off => stores y off) (h.code.frozen (h.run.frozen stores sub))

/-- The rest may cost less. -/
theorem ProcessStop.less
    (h : ProcessStop G V C O S H s t W c depth e back x fl ms os f T k P q m) (le : e' ≤ e) :
    ProcessStop G V C O S H s t W c depth e' back x fl ms os f T k P q m :=
  { h with run := h.run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) le }

/-- The rest of the run may use the state. -/
theorem ProcessStop.go {pc : Word} {post : State → Prop}
    (h : ProcessStop G V C O S H s t W c depth e back x fl ms os f T k P q m)
    (rest : ProcessStop G V C O S H s t W c depth e back x fl ms os f T k P q m →
      Leads G.p G.lib ⟨pc, q, m⟩ post) : Leads G.p G.lib ⟨pc, q, m⟩ post := rest h

/-- The function has refused the block and is about to return in the state `o`. The storage of the
coins can be different, and the coin cache can have fewer coins. -/
def ProcessFails (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView) (S : Given)
    (H : HoldSite) (s : BestStore) (t : Word) (W : Word → Word) (c : CoinState) (depth : Nat)
    (back x fl : Word) (ms os : List (Word × Nat)) (f : List (BitVec 8) → Word)
    (T : Hash256 → List BlockHeader) (k : Nat) (P : Orphans) (o : State) : Prop :=
  ∃ (a : ProcessExit) (ks cs : List (Word × Nat)) (i : Nat), o.pc = a.start ∧ i ≤ c.count ∧
    ProcessRefused H.sp o.mem ∧ ProcessStop G V C O S { H with kept := ks, base := o.mem }
      { s with coins := cs } t W { c with count := i } depth 0 back x fl ms os f T k P o.regs o.mem

/-- A later part can refuse the block. -/
theorem ProcessFails.trans (le : i ≤ c.count)
    (h : ProcessFails G V C O S { H with kept := ks, base := heap } { s with coins := cs } t W
      { c with count := i } depth back x fl ms os f T k P o) :
    ProcessFails G V C O S H s t W c depth back x fl ms os f T k P o := by
  obtain ⟨a, ks', cs', i', at_, le', state⟩ := h
  exact ⟨a, ks', cs', i', at_, le'.trans le, state⟩

end BtcLean.Impl.ISA.RV64.Chain
