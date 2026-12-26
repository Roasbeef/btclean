import BtcLean.Impl.ISA.RV64.CoreGrantStorage
import BtcLean.Impl.ISA.RV64.CoreScriptHashStage
import BtcLean.Impl.ISA.RV64.CoreTransfer
import BtcLean.Impl.ISA.RV64.CoreVectorStorage

/-!
  # The storage of VerifyScript on RV64

  Some steps take the two stacks apart. For them it is enough to know the
  local variables and the list of blocks that the function owns.

  Checked claims:
  * Requests, releases and copies update the list of blocks and keep the
    local variables.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

/-- The local variables and the blocks of VerifyScript. -/
structure VerifyState {p : Permissions} (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory)
    (vals : List (Word × Nat × Word)) (blocks : List (Word × Nat)) : Prop where
  /-- The local variables. -/
  cells : Cells m R.sp vals
  /-- The storage. -/
  work : HeapWork H S base m (blocks ++ mine) k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H R.ranges start m news ∧ ∀ b ∈ blocks, b ∈ news

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {back data src a out out' : Word} {R : VerifyCall}
  {mine blocks more temp rs os : List (Word × Nat)} {k n j cap cap' : Nat}
  {rows rows' : List StackRow} {vals news : List (Word × Nat × Word)} {g : Nat → Word}
  {u : State} {post : State → Prop}

/-- The storage of a full state. -/
theorem VerifyStage.state
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp) :
    VerifyState H S base start R mine k m vals (verifyBlocks out cap rows out' cap' rows' temp) :=
  ⟨h.cells, h.work, h.trail⟩

/-- The order of the blocks does not matter. -/
theorem VerifyState.perm (h : VerifyState H S base start R mine k m vals blocks)
    (order : blocks.Perm more) : VerifyState H S base start R mine k m vals more := by
  obtain ⟨names, trail, own⟩ := h.trail
  exact ⟨h.cells, h.work.perm (order.append_right mine),
    ⟨names, trail, fun b mem => own b (order.mem_iff.mpr mem)⟩⟩

/-- Fewer requests are needed than the state allows. -/
theorem VerifyState.fewer (h : VerifyState H S base start R mine (k + j) m vals blocks) :
    VerifyState H S base start R mine k m vals blocks := { h with work := h.work.fewer }

/-- Ranges on the shared stack are apart from all blocks. -/
theorem VerifyState.away (h : VerifyState H S base start R mine k m vals blocks)
    {r : Word × Nat} (part : Part r S) : ∀ b ∈ blocks, Apart r b := fun b mem =>
  ((h.work.away b (List.mem_append_left _ mem)).mono_right part).symm

/-- A block is in use. -/
theorem VerifyState.owned (h : VerifyState H S base start R mine k m vals blocks)
    {b : Word × Nat} (mem : b ∈ blocks) : H.Owned m b.1 b.2 :=
  Heap.block_owned (h.work.live b (List.mem_append_left _ mem))

/-- Stores to slots of the frame and to blocks keep the state. The new
variables are given. -/
theorem VerifyState.changes (h : VerifyState H S base start R mine k m vals blocks)
    (fixed : VerifyFixed p H lib S base start R)
    (keep : Changes (rs ++ spots R.sp os) m heap) (own : ∀ r ∈ rs, ∃ b ∈ blocks, Part r b)
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) (cells : Cells heap R.sp news) :
    VerifyState H S base start R mine k heap news blocks := by
  have inside : ∀ r ∈ rs ++ spots R.sp os, ∃ q ∈ S :: (blocks ++ mine), Part r q := by
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨b, mem, part⟩ := own r mem
      exact ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩
    · exact ⟨S, List.mem_cons_self, (R.slots fit r mem).trans fixed.frame.inside⟩
  obtain ⟨names, trail, listed⟩ := h.trail
  refine ⟨cells, h.work.changes keep inside, names, trail.changes keep
    (fun r mem => h.work.owned (inside r mem)) fun r mem => ?_, listed⟩
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨b, mem, part⟩ := own r mem
    exact ⟨b, List.mem_append_right _ (listed b mem), part⟩
  · exact ⟨R.range, List.mem_append_left _ (by simp [VerifyCall.ranges]), R.slots fit r mem⟩

/-- The local variables survive stores to other slots and to blocks. -/
theorem VerifyState.kept (h : VerifyState H S base start R mine k m vals blocks)
    (fixed : VerifyFixed p H lib S base start R)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap) (own : ∀ r ∈ rs, ∃ b ∈ blocks, Part r b)
    (gap : ∀ o ∈ os, ∀ z ∈ cellSlots vals, SlotsApart o z)
    (fit : ∀ o ∈ cellSlots vals, (o.1 + 68496#64).toNat + o.2 ≤ 69216) :
    Cells heap R.sp vals := by
  have part {q : Word × Nat} (mem : q ∈ spots R.sp (cellSlots vals)) : Part q S :=
    (R.slots fit q mem).trans fixed.frame.inside
  refine h.cells.keeps keep (fun q mem => h.work.owned ⟨S, List.mem_cons_self, part mem⟩)
    fun r mem q mem' => ?_
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨b, mem, inner⟩ := own r mem
    exact ((h.away (part mem') b mem).mono_right inner).symm
  · exact spots_apart gap r mem q mem'

/-- The slots below the frame that a storage function may change. -/
def scratchSlots : List (Word × Nat) := [(18446744073709547520#64, 4096)]

/-- What all storage calls have in common. The variables avoid the stack
below the frame. -/
def Above (vals : List (Word × Nat × Word)) : Prop :=
  ∀ z ∈ cellSlots vals, SlotsApart (18446744073709547520#64, 4096) z ∧
    (z.1 + 68496#64).toNat + z.2 ≤ 69216

/-- The scratch space is in the range of the function. -/
private theorem scratch (R : VerifyCall) : ∃ r ∈ R.ranges, Part (callRange R.sp) r :=
  ⟨R.range, by simp [VerifyCall.ranges], R.slot 18446744073709547520#64 4096 (by decide)⟩

/-- Its slots avoid the variables. -/
private theorem above_gap (above : Above vals) :
    ∀ o ∈ scratchSlots, ∀ z ∈ cellSlots vals, SlotsApart o z := by
  intro o mem z mem'
  obtain rfl := List.mem_singleton.mp mem
  exact (above z mem').1

/-- A new block from operator new. A large request uses up several units of
the room. -/
theorem VerifyState.createLarge
    (h : VerifyState H S base start R mine (k + units n) u.mem vals blocks)
    (fixed : VerifyFixed p H lib S base start R) (above : Above vals)
    (call : Calling R.sp g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ largeLimit)
    (next : ∀ v, CallSite R.sp g back v →
      H.Grant (spots R.sp scratchSlots) u.mem v.mem n (v.regs 10) →
      VerifyState H S base start R mine k v.mem vals ((v.regs 10, n) :: blocks) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨names, trail, listed⟩ := h.trail
  refine createGrantedLarge fixed.ses fixed.frame (by decide) call even h.work trail
    (scratch R) count pos limit fun v site grant work trail' => ?_
  refine next v site grant ⟨h.kept (rs := []) (os := scratchSlots) fixed grant.keeps (by simp)
    (above_gap above) (fun o mem => (above o mem).2), work, _, trail', ?_⟩
  exact List.forall_mem_cons.mpr ⟨List.mem_cons_self, fun b mem =>
    List.mem_cons_of_mem _ (listed b mem)⟩

/-- A new block from operator new. -/
theorem VerifyState.create (h : VerifyState H S base start R mine (k + 1) u.mem vals blocks)
    (fixed : VerifyFixed p H lib S base start R) (above : Above vals)
    (call : Calling R.sp g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite R.sp g back v →
      H.Grant (spots R.sp scratchSlots) u.mem v.mem n (v.regs 10) →
      VerifyState H S base start R mine k v.mem vals ((v.regs 10, n) :: blocks) →
      Served p lib post v) : Served p lib post u :=
  VerifyState.createLarge (by rw [units_one limit]; exact h) fixed above call even count pos
    (limit.trans (by decide)) next

/-- A block goes back with operator delete. -/
theorem VerifyState.destroy
    (h : VerifyState H S base start R mine k u.mem vals ((data, n) :: blocks))
    (fixed : VerifyFixed p H lib S base start R) (above : Above vals)
    (call : Calling R.sp g m (HeapService.delete).base back u)
    (even : back.toNat % 2 = 0) (block : u.regs 10 = data) (count : u.regs 11 = word n)
    (short : n < 2 ^ 64)
    (next : ∀ v, CallSite R.sp g back v →
      H.Keeps ((data, n) :: spots R.sp scratchSlots) u.mem v.mem →
      VerifyState H S base start R mine k v.mem vals blocks → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨names, trail, listed⟩ := h.trail
  refine destroyBlock fixed.ses fixed.frame (by decide) call even h.work short trail
    (scratch R) ⟨(data, n), List.mem_append_right _ (listed _ List.mem_cons_self), .refl⟩ block
    count fun v site keep work trail' => ?_
  exact next v site keep ⟨h.kept (rs := [(data, n)]) (os := scratchSlots) fixed keep
    (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .refl⟩) (above_gap above)
    (fun o mem => (above o mem).2), work, _, trail', fun b mem =>
      listed b (List.mem_cons_of_mem _ mem)⟩

/-- A copy into a block. -/
theorem VerifyState.move (h : VerifyState H S base start R mine k u.mem vals blocks)
    (fixed : VerifyFixed p H lib S base start R) (above : Above vals)
    (call : Calling R.sp g m (HeapService.move).base back u)
    (even : back.toNat % 2 = 0) (short : n < 2 ^ 64) (dst : u.regs 10 = data)
    (from_ : u.regs 11 = src) (count : u.regs 12 = word n) (own : (data, n) ∈ blocks)
    (read : Span p.readable src n) (away : Apart S (src, n))
    (next : ∀ v, CallSite R.sp g back v → v.regs 10 = data →
      H.Keeps ((data, n) :: spots R.sp scratchSlots) u.mem v.mem →
      ShaReply.argument v.mem data (word n) = ShaReply.argument u.mem src (word n) →
      VerifyState H S base start R mine k v.mem vals blocks → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨names, trail, listed⟩ := h.trail
  have low : Part (callRange R.sp) S := fixed.slot 18446744073709547520#64 4096 (by decide)
  refine transfer fixed.ses fixed.frame (by decide) call even (.inl rfl) h.work trail (scratch R)
    dst from_ count short read (away.mono low)
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ own), .refl⟩ (h.away low _ own)
    ⟨_, List.mem_append_right _ (listed _ own), .refl⟩ fun v site keep same at_ _ _ => ?_
  replace same := moved_argument short same
  have inside : ∀ r ∈ [(data, n)], ∃ b ∈ blocks, Part r b :=
    List.forall_mem_singleton.mpr ⟨_, own, .refl⟩
  have keep' : H.Keeps ((data, n) :: spots R.sp scratchSlots) u.mem v.mem :=
    .changes keep (List.forall_mem_cons.mpr ⟨h.owned own, fun q mem => h.work.owned
      ⟨S, List.mem_cons_self, (R.slots (os := scratchSlots) (by decide) q mem).trans
        fixed.frame.inside⟩⟩)
  exact next v site at_ keep' same (h.changes (rs := [(data, n)]) (os := scratchSlots) fixed keep
    inside (by decide) (h.kept (rs := [(data, n)]) (os := scratchSlots) fixed keep' inside
      (above_gap above) fun o mem => (above o mem).2))

end BtcLean.Impl.ISA.RV64.CoreScriptHash
