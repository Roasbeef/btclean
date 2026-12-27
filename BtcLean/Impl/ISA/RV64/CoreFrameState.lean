import BtcLean.Impl.ISA.HeapQuiet
import BtcLean.Impl.ISA.Cells
import BtcLean.Impl.ISA.RV64.CoreFrameFixed

/-!
  # A routine between two steps on RV64

  A routine has local variables in its frame, blocks that it has asked for
  and a few ranges of its caller that it may change. This module describes
  them for any routine, so that a proof has to name only its variables.

  Checked claims:
  * Stores to the frame, to the blocks and to the caller's ranges keep the
    state.
  * Requests, releases and copies update the list of blocks and keep the
    local variables.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)

/-- The local variables `vals` and the blocks of a routine that has started
with the memory `start`. -/
structure FrameState {p : Permissions} (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (A : FrameShape) (sp : Word) (rest mine : List (Word × Nat)) (k : Nat)
    (m : Memory) (vals : List (Word × Nat × Word)) (blocks : List (Word × Nat)) : Prop where
  /-- The local variables. -/
  cells : Cells m sp vals
  /-- The storage. -/
  work : HeapWork H S base m (blocks ++ mine) k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H (A.range sp :: rest) start m news ∧ ∀ b ∈ blocks, b ∈ news

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell back data src sp : Word} {A : FrameShape}
  {rest mine blocks more rs os : List (Word × Nat)} {k n j : Nat}
  {vals news : List (Word × Nat × Word)} {g : Nat → Word} {u : State} {post : State → Prop}
  {s : HeapService}

/-- A routine starts with its frame and no blocks. -/
theorem FrameState.begin (cells : Cells start sp vals) (work : HeapWork H S base start mine k) :
    FrameState H S base start A sp rest mine k start vals [] :=
  ⟨cells, work, [], .start, by simp⟩

/-- The order of the blocks does not matter. -/
theorem FrameState.perm (h : FrameState H S base start A sp rest mine k m vals blocks)
    (order : blocks.Perm more) : FrameState H S base start A sp rest mine k m vals more := by
  obtain ⟨names, trail, own⟩ := h.trail
  exact ⟨h.cells, h.work.perm (order.append_right mine),
    names, trail, fun b mem => own b (order.mem_iff.mpr mem)⟩

/-- Fewer requests are needed than the state allows. -/
theorem FrameState.fewer (h : FrameState H S base start A sp rest mine (k + j) m vals blocks) :
    FrameState H S base start A sp rest mine k m vals blocks := { h with work := h.work.fewer }

/-- Some variables are no longer of interest. -/
theorem FrameState.forget (h : FrameState H S base start A sp rest mine k m vals blocks)
    (sub : ∀ v ∈ news, v ∈ vals) : FrameState H S base start A sp rest mine k m news blocks :=
  { h with cells := fun v mem => h.cells v (sub v mem) }

/-- Ranges on the shared stack are apart from all blocks. -/
theorem FrameState.away (h : FrameState H S base start A sp rest mine k m vals blocks)
    {r : Word × Nat} (part : Part r S) : ∀ b ∈ blocks, Apart r b := fun b mem =>
  ((h.work.away b (List.mem_append_left _ mem)).mono_right part).symm

/-- A block is in use. -/
theorem FrameState.owned (h : FrameState H S base start A sp rest mine k m vals blocks)
    {b : Word × Nat} (mem : b ∈ blocks) : H.Owned m b.1 b.2 :=
  Heap.block_owned (h.work.live b (List.mem_append_left _ mem))

/-- Its own stores count as such in the account of the storage. -/
theorem FrameState.own (h : FrameState H S base start A sp rest mine k m vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest) (keep : Changes (rs ++ spots sp os) m heap)
    (own : ∀ r ∈ rs, ∃ q ∈ rest ++ blocks, Part r q) (fit : A.Fits os) :
    H.Keeps (rs ++ spots sp os) m heap :=
  .changes keep fun r mem => h.work.owned (fixed.within own fit r mem)

/-- Stores to slots of the frame, to blocks and to the caller's ranges keep
the state. The new variables are given. -/
theorem FrameState.changes (h : FrameState H S base start A sp rest mine k m vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest) (keep : Changes (rs ++ spots sp os) m heap)
    (own : ∀ r ∈ rs, ∃ q ∈ rest ++ blocks, Part r q) (fit : A.Fits os)
    (cells : Cells heap sp news) :
    FrameState H S base start A sp rest mine k heap news blocks := by
  have inside := fixed.within (mine := mine) own fit
  obtain ⟨names, trail, listed⟩ := h.trail
  refine ⟨cells, h.work.changes keep inside, names, trail.changes keep
    (fun r mem => h.work.owned (inside r mem)) fun r mem => ?_, listed⟩
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨q, mem, part⟩ := own r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨q, List.mem_append_left _ (List.mem_cons_of_mem _ mem), part⟩
    · exact ⟨q, List.mem_append_right _ (listed q mem), part⟩
  · exact ⟨A.range sp, List.mem_append_left _ List.mem_cons_self, A.slots fit r mem⟩

/-- Slots survive stores to other slots, to blocks and to the caller's
ranges. -/
theorem FrameState.gap (h : FrameState H S base start A sp rest mine k m vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest)
    (own : ∀ r ∈ rs, ∃ q ∈ rest ++ blocks, Part r q) {zs : List (Word × Nat)}
    (gap : ∀ o ∈ os, ∀ z ∈ zs, SlotsApart o z) (fit : A.Fits zs) :
    ∀ r ∈ rs ++ spots sp os, ∀ q ∈ spots sp zs, Apart r q := by
  intro r mem q mem'
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨b, mem, inner⟩ := own r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ((fixed.apart b mem).mono (A.slots fit q mem')).symm.mono inner
    · exact ((h.away (fixed.stacked fit q mem') b mem).mono_right inner).symm
  · exact spots_apart gap r mem q mem'

/-- The local variables survive such stores. -/
theorem FrameState.kept (h : FrameState H S base start A sp rest mine k m vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest) (keep : H.Keeps (rs ++ spots sp os) m heap)
    (own : ∀ r ∈ rs, ∃ q ∈ rest ++ blocks, Part r q)
    (gap : ∀ o ∈ os, ∀ z ∈ cellSlots vals, SlotsApart o z) (fit : A.Fits (cellSlots vals)) :
    Cells heap sp vals :=
  h.cells.keeps keep (fun q mem => h.work.owned ⟨S, List.mem_cons_self, fixed.stacked fit q mem⟩)
    (h.gap fixed own gap fit)

/-- Stores that miss the variables keep the whole state. -/
theorem FrameState.store (h : FrameState H S base start A sp rest mine k m vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest) (keep : Changes (rs ++ spots sp os) m heap)
    (own : ∀ r ∈ rs, ∃ q ∈ rest ++ blocks, Part r q) (fit : A.Fits os)
    (gap : ∀ o ∈ os, ∀ z ∈ cellSlots vals, SlotsApart o z) (fits : A.Fits (cellSlots vals)) :
    FrameState H S base start A sp rest mine k heap vals blocks :=
  h.changes fixed keep own fit (h.kept fixed (h.own fixed keep own fit) own gap fits)

/-- So does a step that also writes ranges on which no caller relies. -/
theorem FrameState.quiet (h : FrameState H S base start A sp rest mine k m vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest)
    (keep : H.Quiet (rs ++ spots sp os) m heap) (own : ∀ r ∈ rs, ∃ q ∈ rest, Part r q)
    (fit : A.Fits os) (gap : ∀ o ∈ os, ∀ z ∈ cellSlots vals, SlotsApart o z)
    (fits : A.Fits (cellSlots vals)) :
    FrameState H S base start A sp rest mine k heap vals blocks := by
  obtain ⟨names, trail, listed⟩ := h.trail
  refine ⟨h.kept fixed keep.keeps (fun r mem => ?_) gap fits, h.work.quiet keep fun r mem => ?_,
    names, trail.quiet keep fun r mem => ?_, listed⟩
  · obtain ⟨q, mem, part⟩ := own r mem
    exact ⟨q, List.mem_append_left _ mem, part⟩
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨q, mem, part⟩ := own r mem
      exact part.trans (fixed.inside q mem)
    · exact fixed.stacked fit r mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨q, mem, part⟩ := own r mem
      exact ⟨q, List.mem_cons_of_mem _ mem, part⟩
    · exact ⟨A.range sp, List.mem_cons_self, A.slots fit r mem⟩

/-- The local variables avoid the stack below the frame. -/
def Clearance (A : FrameShape) (vals : List (Word × Nat × Word)) : Prop :=
  ∀ z ∈ cellSlots vals, SlotsApart (18446744073709547520#64, 4096) z ∧
    (z.1 + BitVec.ofNat 64 A.depth).toNat + z.2 ≤ A.depth + A.size

/-- Their slots are apart from those of storage calls. -/
theorem Clearance.gap (above : Clearance A vals) :
    ∀ o ∈ callSlots, ∀ z ∈ cellSlots vals, SlotsApart o z := by
  intro o mem z mem'
  obtain rfl := List.mem_singleton.mp mem
  exact (above z mem').1

/-- They are in the frame. -/
theorem Clearance.fits (above : Clearance A vals) : A.Fits (cellSlots vals) :=
  fun z mem => (above z mem).2

/-- A routine that this one has called changes only slots and ranges that it
was given. The variables stay as they are. -/
theorem FrameState.callee {given : List (Word × Nat)}
    (h : FrameState H S base start A sp rest mine k m vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest)
    (trail : HeapTrail H (rs ++ spots sp os) m heap given)
    (work : HeapWork H S base heap (blocks ++ mine) j)
    (own : ∀ r ∈ rs, ∃ q ∈ rest ++ blocks, Part r q) (fit : A.Fits os)
    (gap : ∀ o ∈ os, ∀ z ∈ cellSlots vals, SlotsApart o z) (fits : A.Fits (cellSlots vals)) :
    FrameState H S base start A sp rest mine j heap vals blocks := by
  obtain ⟨names, before, listed⟩ := h.trail
  refine ⟨h.kept fixed trail.keeps own gap fits, work, _, before.trans trail fun r mem => ?_,
    fun b mem => List.mem_append_right _ (listed b mem)⟩
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨q, mem, part⟩ := own r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨q, List.mem_append_left _ (List.mem_cons_of_mem _ mem), part⟩
    · exact ⟨q, List.mem_append_right _ (listed q mem), part⟩
  · exact ⟨A.range sp, List.mem_append_left _ List.mem_cons_self, A.slots fit r mem⟩

/-- The state after a request that returned the block at `data`. -/
private theorem FrameState.granted {k' : Nat}
    (h : FrameState H S base start A sp rest mine k' u.mem vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest) (above : Clearance A vals)
    (grant : H.Grant [callRange sp] u.mem m n data)
    (work : HeapWork H S base m ((data, n) :: (blocks ++ mine)) k)
    (trail : ∃ news, HeapTrail H (A.range sp :: rest) start m ((data, n) :: news) ∧
      ∀ b ∈ blocks, b ∈ news) :
    FrameState H S base start A sp rest mine k m vals ((data, n) :: blocks) := by
  obtain ⟨names, trail, listed⟩ := trail
  exact ⟨h.kept (rs := []) (os := callSlots) fixed grant.keeps (by simp) above.gap above.fits,
    work, _, trail, List.forall_mem_cons.mpr ⟨List.mem_cons_self, fun b mem =>
      List.mem_cons_of_mem _ (listed b mem)⟩⟩

/-- A new block from operator new. A large request uses up several units of
the room. -/
theorem FrameState.createLarge
    (h : FrameState H S base start A sp rest mine (k + units n) u.mem vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest) (above : Clearance A vals)
    (call : Calling sp g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ largeLimit)
    (next : ∀ v, CallSite sp g back v → v.regs 10 ≠ 0 → (v.regs 10).toNat % 16 = 0 →
      H.Keeps (spots sp callSlots) u.mem v.mem →
      FrameState H S base start A sp rest mine k v.mem vals ((v.regs 10, n) :: blocks) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨names, trail, listed⟩ := h.trail
  refine createGrantedLarge fixed.ses fixed.frame (fixed.calls _ (List.mem_singleton_self _)) call
    even h.work trail fixed.scratch count pos limit fun v site grant work trail' => ?_
  exact next v site grant.nonzero grant.aligned grant.keeps
    (h.granted fixed above grant work ⟨_, trail', listed⟩)

/-- A new block from operator new. -/
theorem FrameState.create (h : FrameState H S base start A sp rest mine (k + 1) u.mem vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest) (above : Clearance A vals)
    (call : Calling sp g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite sp g back v → v.regs 10 ≠ 0 → (v.regs 10).toNat % 16 = 0 →
      H.Keeps (spots sp callSlots) u.mem v.mem →
      FrameState H S base start A sp rest mine k v.mem vals ((v.regs 10, n) :: blocks) →
      Served p lib post v) : Served p lib post u :=
  FrameState.createLarge (by rw [units_one limit]; exact h) fixed above call even count pos
    (limit.trans (by decide)) next

/-- A new block from malloc. A large request uses up several units of the
room. -/
theorem FrameState.requestLarge
    (h : FrameState H S base start A sp rest mine (k + units n) u.mem vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest) (above : Clearance A vals)
    (call : Calling sp g m (HeapService.malloc).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ largeLimit)
    (next : ∀ v, CallSite sp g back v → v.regs 10 ≠ 0 → (v.regs 10).toNat % 16 = 0 →
      H.Keeps (spots sp callSlots) u.mem v.mem →
      FrameState H S base start A sp rest mine k v.mem vals ((v.regs 10, n) :: blocks) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨names, trail, listed⟩ := h.trail
  refine CoreSpend.requestLarge fixed.ses fixed.frame (fixed.calls _ (List.mem_singleton_self _))
    call even h.work trail fixed.scratch count pos limit fun v site grant work trail' => ?_
  exact next v site grant.nonzero grant.aligned grant.keeps
    (h.granted fixed above grant work ⟨_, trail', listed⟩)

/-- A new block from malloc. -/
theorem FrameState.request
    (h : FrameState H S base start A sp rest mine (k + 1) u.mem vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest) (above : Clearance A vals)
    (call : Calling sp g m (HeapService.malloc).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite sp g back v → v.regs 10 ≠ 0 → (v.regs 10).toNat % 16 = 0 →
      H.Keeps (spots sp callSlots) u.mem v.mem →
      FrameState H S base start A sp rest mine k v.mem vals ((v.regs 10, n) :: blocks) →
      Served p lib post v) : Served p lib post u :=
  FrameState.requestLarge (by rw [units_one limit]; exact h) fixed above call even count pos
    (limit.trans (by decide)) next

/-- A block goes back with operator delete. -/
theorem FrameState.destroy
    (h : FrameState H S base start A sp rest mine k u.mem vals ((data, n) :: blocks))
    (fixed : FrameFixed p H lib S base cell A sp rest) (above : Clearance A vals)
    (call : Calling sp g m (HeapService.delete).base back u)
    (even : back.toNat % 2 = 0) (block : u.regs 10 = data) (count : u.regs 11 = word n)
    (short : n < 2 ^ 64)
    (next : ∀ v, CallSite sp g back v →
      H.Keeps ((data, n) :: spots sp callSlots) u.mem v.mem →
      FrameState H S base start A sp rest mine k v.mem vals blocks → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨names, trail, listed⟩ := h.trail
  refine destroyBlock fixed.ses fixed.frame (fixed.calls _ (List.mem_singleton_self _)) call
    even h.work short trail fixed.scratch
    ⟨(data, n), List.mem_append_right _ (listed _ List.mem_cons_self), .refl⟩ block count
    fun v site keep work trail' => ?_
  exact next v site keep ⟨h.kept (rs := [(data, n)]) (os := callSlots) fixed keep
    (List.forall_mem_singleton.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, .refl⟩)
    above.gap above.fits, work, _, trail', fun b mem => listed b (List.mem_cons_of_mem _ mem)⟩

/-- A block goes back with free. -/
theorem FrameState.release
    (h : FrameState H S base start A sp rest mine k u.mem vals ((data, n) :: blocks))
    (fixed : FrameFixed p H lib S base cell A sp rest) (above : Clearance A vals)
    (call : Calling sp g m (HeapService.free).base back u)
    (even : back.toNat % 2 = 0) (block : u.regs 10 = data)
    (next : ∀ v, CallSite sp g back v →
      H.Keeps ((data, n) :: spots sp callSlots) u.mem v.mem →
      FrameState H S base start A sp rest mine k v.mem vals blocks → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨names, trail, listed⟩ := h.trail
  refine giveBack fixed.ses fixed.frame (fixed.calls _ (List.mem_singleton_self _)) call
    even h.work trail fixed.scratch
    ⟨(data, n), List.mem_append_right _ (listed _ List.mem_cons_self), .refl⟩ block
    fun v site effect work trail' => ?_
  exact next v site effect.keeps ⟨h.kept (rs := [(data, n)]) (os := callSlots) fixed effect.keeps
    (List.forall_mem_singleton.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, .refl⟩)
    above.gap above.fits, work, _, trail', fun b mem => listed b (List.mem_cons_of_mem _ mem)⟩

/-- A copy into a block. -/
theorem FrameState.move (h : FrameState H S base start A sp rest mine k u.mem vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest) (above : Clearance A vals)
    (call : Calling sp g m s.base back u) (kind : s = .move ∨ s = .copy ∧ Apart (data, n) (src, n))
    (even : back.toNat % 2 = 0) (short : n < 2 ^ 64) (dst : u.regs 10 = data)
    (from_ : u.regs 11 = src) (count : u.regs 12 = word n) (own : (data, n) ∈ blocks)
    (read : Span p.readable src n) (away : Apart S (src, n))
    (next : ∀ v, CallSite sp g back v → v.regs 10 = data →
      H.Keeps ((data, n) :: spots sp callSlots) u.mem v.mem →
      ShaReply.argument v.mem data (word n) = ShaReply.argument u.mem src (word n) →
      FrameState H S base start A sp rest mine k v.mem vals blocks → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨names, trail, listed⟩ := h.trail
  have low : Part (callRange sp) S := fixed.stacked fixed.calls _ (List.mem_singleton_self _)
  have inside : ∀ r ∈ [(data, n)], ∃ q ∈ rest ++ blocks, Part r q :=
    List.forall_mem_singleton.mpr ⟨_, List.mem_append_right _ own, .refl⟩
  refine transfer fixed.ses fixed.frame (fixed.calls _ (List.mem_singleton_self _)) call even kind
    h.work trail fixed.scratch dst from_ count short read (away.mono low)
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ own), .refl⟩ (h.away low _ own)
    ⟨_, List.mem_append_right _ (listed _ own), .refl⟩ fun v site keep same at_ _ _ => ?_
  exact next v site at_ (h.own (rs := [(data, n)]) (os := callSlots) fixed keep inside fixed.calls)
    (moved_argument short same) (h.store (rs := [(data, n)]) (os := callSlots) fixed keep inside
      fixed.calls above.gap above.fits)

end BtcLean.Impl.ISA.RV64.CoreSpend
