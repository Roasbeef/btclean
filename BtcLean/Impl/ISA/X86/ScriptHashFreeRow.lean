import BtcLean.Impl.ISA.X86.ScriptHashFree

/-!
  # The release of one element or one outer block on x86-64

  Checked claims:
  * The call releases the element and keeps all others.
  * An element without a block needs no call.
  * The same holds for the outer blocks.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs cur back code : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k : Nat} {rest others : List StackRow}
  {row : StackRow} {one two : Word × Nat} {vals : List (Word × Nat × Word)}
  {g : Nat → Word} {u : State} {post : State → Prop}

/-- The return link of a call keeps both arrays. -/
theorem ReleaseState.link
    (h : ReleaseState H S base start R mine k m vals one cur rest two others code)
    (fixed : VerifyFixed p H lib S base start fs R) (above : Above vals) {pc : Word}
    (call : Calling R.sp fs g m pc back u) :
    ReleaseState H S base start R mine k u.mem vals one cur rest two others code :=
  h.frame (os := [(18446744073709551608#64, 8)]) fixed
    (.changes (linkChanges call) fun r mem => h.state.work.owned ⟨S, List.mem_cons_self,
      (R.slots (os := [(18446744073709551608#64, 8)]) (by decide) r mem).trans
        fixed.frame.inside⟩) (by decide)
    (h.state.call fixed call above.link fun z mem => (above z mem).2.2)

/-- An element without a block needs no call. -/
theorem ReleaseState.skip
    (h : ReleaseState H S base start R mine k m vals one cur (row :: rest) two others code)
    (fixed : VerifyFixed p H lib S base start fs R) (null : row.ptr = 0) :
    ReleaseState H S base start R mine k m vals one (cur + 24#64) rest two others code := by
  have none : row.cap = 0 := (h.here 0 (Nat.zero_lt_succ _)).null.mpr null
  have same : releaseBlocks one (row :: rest) two others = releaseBlocks one rest two others := by
    simp [releaseBlocks, rowBlocks, StackRow.blocks, scriptBlocks, none]
  exact h.pop (rs := []) (os := []) fixed Heap.Keeps.refl (by simp) (by simp) (same ▸ h.state)

/-- The call releases the first element. -/
theorem ReleaseState.freeRow
    (h : ReleaseState H S base start R mine k m vals one cur (row :: rest) two others code)
    (fixed : VerifyFixed p H lib S base start fs R) (above : Above vals)
    (call : Calling R.sp fs g m (HeapService.delete).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (some : row.ptr ≠ 0) (block : u.regs 7 = row.ptr)
    (count : u.regs 6 = word row.cap)
    (next : ∀ v, CallSite R.sp fs g back v →
      ReleaseState H S base start R mine k v.mem vals one (cur + 24#64) rest two others code →
      Served p lib post v) : Served p lib post u := by
  have at_ := h.here 0 (Nat.zero_lt_succ _)
  have small := at_.small
  have pos : row.cap ≠ 0 := fun none => some (at_.null.mp none)
  have h1 := h.link fixed above call
  have split : releaseBlocks one (row :: rest) two others =
      (row.ptr, row.cap) :: releaseBlocks one rest two others := by
    simp [releaseBlocks, rowBlocks, StackRow.blocks, blocks_some pos]
  dsimp only [List.getElem_cons_zero] at small
  exact (split ▸ h1.state).destroy fixed above call df user block count (by omega)
    fun v site keep state => next v site (h1.pop (rs := [(row.ptr, row.cap)])
      (os := scratchSlots) fixed keep (List.forall_mem_singleton.mpr (by
        rw [StackRow.blocks, blocks_some pos]
        exact List.mem_singleton_self _)) (by decide) state)

/-- An array without an outer block needs no call. -/
theorem ReleaseState.skipOuter
    (h : ReleaseState H S base start R mine k m vals one cur [] two others code)
    (fixed : VerifyFixed p H lib S base start fs R) (null : one.1 = 0) :
    ReleaseState H S base start R mine k m vals two two.1 others (0, 0) [] code := by
  have none := h.null.mpr null
  have same : releaseBlocks one [] two others = scriptBlocks two.1 two.2 ++ rowBlocks others := by
    simp [releaseBlocks, rowBlocks, scriptBlocks, none]
  exact h.turn (rs := []) (os := []) fixed Heap.Keeps.refl (by simp) (by simp) (same ▸ h.state)

/-- The call releases the outer block. -/
theorem ReleaseState.freeOuter
    (h : ReleaseState H S base start R mine k m vals one cur [] two others code)
    (fixed : VerifyFixed p H lib S base start fs R) (above : Above vals)
    (call : Calling R.sp fs g m (HeapService.delete).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (some : one.1 ≠ 0) (block : u.regs 7 = one.1)
    (count : u.regs 6 = word one.2)
    (next : ∀ v, CallSite R.sp fs g back v →
      ReleaseState H S base start R mine k v.mem vals two two.1 others (0, 0) [] code →
      Served p lib post v) : Served p lib post u := by
  have small := h.small
  have pos : one.2 ≠ 0 := fun none => some (h.null.mp none)
  have h1 := h.link fixed above call
  have split : releaseBlocks one [] two others =
      (one.1, one.2) :: (scriptBlocks two.1 two.2 ++ rowBlocks others) := by
    simp [releaseBlocks, rowBlocks, blocks_some pos]
  exact (split ▸ h1.state).destroy fixed above call df user block count (by omega)
    fun v site keep state => next v site (h1.turn (rs := [(one.1, one.2)])
      (os := scratchSlots) fixed keep (List.forall_mem_singleton.mpr (by
        rw [blocks_some pos]
        exact List.mem_singleton_self _)) (by decide) state)

end BtcLean.Impl.ISA.X86.ScriptHash
