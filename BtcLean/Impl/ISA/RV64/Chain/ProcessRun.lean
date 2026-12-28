import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCells
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.ProcessSlots

/-!
  # The state between the parts of btcd's ProcessBlock

  The function holds the lock of the BlockChain. It has the hash of the block, and the structure
  btcutil.Block remembers it.

  Checked claims:
  * `ProcessRun.move`, `ProcessRun.next`: the state behind a call.
  * `ProcessRun.scratch`, `ProcessRun.put`: the state behind writes to the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function is running. The block `B` is at `x`, and its hash is at `p`. -/
structure ProcessRun (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader) (W : Word → Word)
    (c : CoinState) (depth e : Nat) (back x g p : Word) (B : BtcLean.Block) (j : Nat)
    (q : Nat → Word) (m : Memory) : Prop where
  /-- It owns the best chain, its frame and the fields of the block that change. -/
  run : HoldRun G V C S H ((x + 8#64, 64) :: processFrame H) n s t l W c depth e q m
  /-- The local variables. -/
  slots : ProcessSlots H.sp back H.b x g m
  /-- The pointer to the hash. -/
  place : readLE m (H.sp + 136#64) 8 = p
  /-- The function has the lock. -/
  taken : LockAt m (H.b + 124#64) 1#64 0xc0000000#64 0#64
  /-- The fields of the block. -/
  cells : BlockCells G S m [] x B j

/-- The part of the frame that has no variable which stays the same until the return. -/
abbrev processScratch (sp : Word) : List (Word × Nat) :=
  [(sp + 8#64, 52), (sp + 64#64, 72), (sp + 160#64, 48)]

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {n n' rs ks : List (Word × Nat)} {s s' : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c c' : CoinState} {depth e e' : Nat} {back x g g' p p' : Word}
  {B : BtcLean.Block} {j : Nat} {q q' : Nat → Word} {m m' heap : Memory}

/-- The state behind a call that writes the arguments, the coins and local variables that the
function no longer needs. The storage that the function reads can be different. -/
theorem ProcessRun.move (h : ProcessRun G V C S H n s t l W c depth e back x g p B j q m)
    (run : HoldRun G V C S { H with kept := ks, base := m' } ((x + 8#64, 64) :: processFrame H) n'
      s' t l W c' depth e' q' heap) (sub : Covered rs (processScratch H.sp))
    (spares : Spares ((x + 8#64, 64) :: processFrame H) rs m heap) :
    ProcessRun G V C S { H with kept := ks, base := m' } n' s' t l W c' depth e' back x g p B j q'
      heap := by
  obtain ⟨before, slots, place, taken, cells⟩ := h
  replace spares : Spares ((x + 8#64, 64) :: processFrame H) (processScratch H.sp) m heap :=
    fun r mem y hit off => spares r mem y hit (outside_iff.mpr fun u one other => by
      obtain ⟨v, at_, part⟩ := sub u one
      exact outside_iff.mp off v at_ (part y other))
  hold_facts
  have cell : Same (x + 8#64, 64) m heap := by region
  have slot : Same (H.sp + 136#64, 8) m heap := by region
  exact ⟨run, slots.same (by region) (by region) (by region) (by region) (by region),
    (slot.read .refl).trans place, taken.same (by region), cells.same (by region)
      ((cell.read (by region)).trans cells.height) (List.Subset.refl _)
        fun _ mem => (nomatch mem)⟩

/-- The state behind such a call that keeps the storage. -/
theorem ProcessRun.next (h : ProcessRun G V C S H n s t l W c depth e back x g p B j q m)
    (run : HoldRun G V C S H ((x + 8#64, 64) :: processFrame H) n' s' t l W c' depth e' q' heap)
    (sub : Covered rs (processScratch H.sp))
    (spares : Spares ((x + 8#64, 64) :: processFrame H) rs m heap) :
    ProcessRun G V C S H n' s' t l W c' depth e' back x g p B j q' heap :=
  h.move (ks := H.kept) (m' := H.base) run sub spares

/-- The function writes such variables itself. -/
theorem ProcessRun.scratch (h : ProcessRun G V C S H n s t l W c depth e back x g p B j q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (stores : Changes (processScratch H.sp) m heap) (top : q' 2 = q 2) (thread : q' 27 = q 27) :
    ProcessRun G V C S H n s t l W c depth e back x g p B j q' heap := by
  refine h.next (h.run.scratch lib coins (Changes.parts stores ?_) top thread)
    (rs := processScratch H.sp) (fun r mem => ⟨r, mem, .refl⟩) fun _ _ y _ off => stores y off
  change Covered (processScratch H.sp) _
  delta processScratch processFrame
  region

/-- The function stores the pointer to the hash. -/
theorem ProcessRun.put (h : ProcessRun G V C S H n s t l W c depth e back x g p B j q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (stores : Changes [(H.sp + 136#64, 8)] m heap) (place : readLE heap (H.sp + 136#64) 8 = p')
    (same : q' 2 = q 2) (thread : q' 27 = q 27) :
    ProcessRun G V C S H n s t l W c depth e back x g p' B j q' heap := by
  obtain ⟨run, slots, -, taken, cells⟩ := h
  hold_facts
  have cell : Same (x + 8#64, 64) m heap := by region
  exact ⟨run.scratch lib coins (Changes.parts stores (by change Covered _ _; region)) same thread,
    slots.same (by region) (by region) (by region) (by region) (by region), place,
    taken.same (by region), cells.same (by region) ((cell.read (by region)).trans cells.height)
      (List.Subset.refl _) fun _ mem => (nomatch mem)⟩

/-- The function stores the flags that it uses from now on. -/
theorem ProcessRun.flag (h : ProcessRun G V C S H n s t l W c depth e back x g p B j q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (stores : Changes [(H.sp + 60#64, 4)] m heap) (flags : readLE heap (H.sp + 60#64) 4 = g')
    (same : q' 2 = q 2) (thread : q' 27 = q 27) :
    ProcessRun G V C S H n s t l W c depth e back x g' p B j q' heap := by
  obtain ⟨run, slots, place, taken, cells⟩ := h
  hold_facts
  have cell : Same (x + 8#64, 64) m heap := by region
  have slot : Same (H.sp + 136#64, 8) m heap := by region
  exact ⟨run.scratch lib coins (Changes.parts stores (by change Covered _ _; region)) same thread,
    ⟨(Same.read (r := (H.sp, 8)) (by region) (by region)).trans slots.back,
      (Same.read (r := (H.sp + 224#64, 24)) (by region) (by region)).trans slots.chain,
      (Same.read (r := (H.sp + 224#64, 24)) (by region) (by region)).trans slots.block, flags,
      (Same.read (r := (H.sp + 208#64, 8)) (by region) (by region)).trans slots.closure,
      (Same.read (r := (H.sp + 144#64, 16)) (by region) (by region)).trans slots.code,
      (Same.read (r := (H.sp + 144#64, 16)) (by region) (by region)).trans slots.lock⟩,
    (slot.read .refl).trans place, taken.same (by region),
    cells.same (by region) ((cell.read (by region)).trans cells.height) (List.Subset.refl _)
      fun _ mem => (nomatch mem)⟩

/-- The rest may cost less. -/
theorem ProcessRun.less (h : ProcessRun G V C S H n s t l W c depth e back x g p B j q m)
    (le : e' ≤ e) : ProcessRun G V C S H n s t l W c depth e' back x g p B j q m :=
  { h with run := h.run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) le }

/-- The rest of the run may use the state. -/
theorem ProcessRun.go {pc : Word} {post : State → Prop}
    (h : ProcessRun G V C S H n s t l W c depth e back x g p B j q m)
    (rest : ProcessRun G V C S H n s t l W c depth e back x g p B j q m →
      Leads G.p G.lib ⟨pc, q, m⟩ post) : Leads G.p G.lib ⟨pc, q, m⟩ post := rest h

end BtcLean.Impl.ISA.RV64.Chain
