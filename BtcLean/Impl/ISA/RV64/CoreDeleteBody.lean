import BtcLean.Impl.ISA.HeapScriptAppend
import BtcLean.Impl.ISA.RV64.CoreDeleteLive
import BtcLean.Impl.ISA.RV64.CoreStorage
import BtcLean.Impl.ISA.RV64.CoreTransfer

/-!
  # The storage of FindAndDelete on RV64

  During the scan the frame holds the saved registers, two addresses and
  the iterator. The new script is an object in the frame.

  Checked claims:
  * Stores to other slots keep these words and the new script.
  * So do calls of the storage functions.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)
open X86 (Slots Counts.value)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap start : Memory} {sp cell back data cur next : Word}
  {own mine news os rs : List (Word × Nat)} {k n c cap : Nat} {g : Nat → Word} {out : List UInt8}

/-- The whole frame, with the stack below it. -/
def deleteRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 4096, 4320)

/-- What the memory satisfies between two steps, apart from the result. -/
structure DeleteFrame (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (own news : List (Word × Nat)) (k : Nat) (g : Nat → Word) (sp cell back cur : Word)
    (m : Memory) : Prop where
  /-- The storage in use. -/
  work : HeapWork H S base m own k
  /-- The caller's bytes outside the frame are unchanged. -/
  trail : HeapTrail H [deleteRange sp] start m news
  /-- The words that the epilogue reads. -/
  saved : Slots m sp (deleteSaved g (readLE base cell 8) back)
  /-- The two spilled addresses. -/
  args : Slots m sp (deleteArgs sp)
  /-- The iterator. -/
  iter : readLE m (sp + 64#64) 8 = cur

/-- The slots miss `n` bytes at the offset `o`. -/
def Beside (os : List (Word × Nat)) (o : Word) (n : Nat) : Prop :=
  ∀ r ∈ os, ∀ i : Fin n, r.2 ≤ (o + BitVec.ofNat 64 i.val - r.1).toNat

/-- Slots in the frame that hold neither saved words nor spilled
addresses. -/
def Loose (os : List (Word × Nat)) : Prop :=
  (∀ o ∈ os, (o.1 + BitVec.ofNat 64 4096).toNat + o.2 ≤ 4320) ∧ Beside os 0 16 ∧ Beside os 104 120

instance (os : List (Word × Nat)) (o : Word) (n : Nat) : Decidable (Beside os o n) := by
  unfold Beside
  infer_instance

instance (os : List (Word × Nat)) : Decidable (Loose os) := by
  unfold Loose
  infer_instance

/-- Slots at fixed offsets belong to the frame. -/
theorem deleteSpots (sp : Word)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 4096).toNat + o.2 ≤ 4320) :
    ∀ r ∈ spots sp os, Part r (deleteRange sp) := by
  intro r mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  have := Part.offsets (sp := sp) (o := o.1) (b := 18446744073709547520#64) (n := o.2) (k := 4320)
    (by
      have := fit o own
      rwa [show o.1 - 18446744073709547520#64 = o.1 + BitVec.ofNat 64 4096 by
        rw [BitVec.sub_eq_add_neg]; rfl])
  rwa [deleteRange, BitVec.sub_eq_add_neg]

/-- One slot belongs to the frame. -/
theorem deletePart (sp o : Word) (n : Nat) (fit : (o + BitVec.ofNat 64 4096).toNat + n ≤ 4320) :
    Part (sp + o, n) (deleteRange sp) :=
  deleteSpots sp (os := [(o, n)]) (by simpa using fit) _ (by simp [spots])

/-- Stores to working slots keep the facts. They may move the iterator. -/
theorem DeleteFrame.move (h : DeleteFrame H S base start own news k g sp cell back cur m)
    (frame : StackFrame S 4096 224 sp) (keep : Changes (spots sp os) m heap) (loose : Loose os)
    (iter : readLE heap (sp + 64#64) 8 = next) :
    DeleteFrame H S base start own news k g sp cell back next heap :=
  ⟨frame.changes h.work keep loose.1,
    h.trail.changes keep (frame.owned h.work loose.1) fun r mem =>
      ⟨_, by simp, deleteSpots sp loose.1 r mem⟩,
    h.saved.changes keep (lo := 104) (n := 120) (StackBlock.clearSpot sp 104 120 loose.2.2)
      (by simp [deleteSaved]),
    h.args.changes keep (lo := 0) (n := 16) (StackBlock.clearSpot sp 0 16 loose.2.1)
      (by simp [deleteArgs]), iter⟩

/-- Stores to the other working slots keep the iterator as well. -/
theorem DeleteFrame.stores (h : DeleteFrame H S base start own news k g sp cell back cur m)
    (frame : StackFrame S 4096 224 sp) (keep : Changes (spots sp os) m heap) (loose : Loose os)
    (off : Beside os 64 8) : DeleteFrame H S base start own news k g sp cell back cur heap :=
  h.move frame keep loose ((keep.read (StackBlock.clearSpot sp 64 8 off)).trans h.iter)

/-- Stores to the new object or to a block of its own keep the facts. -/
theorem DeleteFrame.touch (h : DeleteFrame H S base start own news k g sp cell back cur m)
    (frame : StackFrame S 4096 224 sp) (keep : Changes rs m heap)
    (each : ∀ r ∈ rs, Part r (sp + 72#64, 32) ∨ ∃ b ∈ own, b ∈ news ∧ Part r b) :
    DeleteFrame H S base start own news k g sp cell back cur heap := by
  have inside (r) (mem : r ∈ rs) : ∃ b ∈ S :: own, Part r b := by
    rcases each r mem with part | ⟨b, mem, -, part⟩
    · exact ⟨S, by simp, part.trans (frame.slot 72 32 (by decide))⟩
    · exact ⟨b, by simp [mem], part⟩
  have clear (o : Word) (n : Nat) (apart : Apart (sp + 72#64, 32) (sp + o, n))
      (fit : (o + BitVec.ofNat 64 4096).toNat + n ≤ 4096 + 224) : Clear rs (sp + o) n := by
    refine Clear.apart (r := (sp + o, n)) fun r mem => ?_
    rcases each r mem with part | ⟨b, own, -, part⟩
    · exact apart.mono part
    · exact ((h.work.away b own).mono part).mono_right (frame.slot o n fit)
  refine ⟨h.work.changes keep inside, h.trail.changes keep (fun r mem => h.work.owned
      (inside r mem)) fun r mem => ?_,
    h.saved.changes keep (lo := 104) (n := 120) (clear 104 120 (apart_offsets (by decide))
      (by decide)) (by simp [deleteSaved]),
    h.args.changes keep (lo := 0) (n := 16) (clear 0 16 (apart_offsets (by decide))
      (by decide)) (by simp [deleteArgs]),
    (keep.read (clear 64 8 (apart_offsets (by decide)) (by decide))).trans h.iter⟩
  rcases each r mem with part | ⟨b, -, known, part⟩
  · exact ⟨_, by simp, part.trans (deletePart sp 72 32 (by decide))⟩
  · exact ⟨b, by simp [known], part⟩

/-- The scratch of a call is part of the frame. -/
theorem deleteScratch (sp : Word) : ∃ r ∈ [deleteRange sp], Part (callRange sp) r :=
  ⟨_, by simp, deletePart sp 18446744073709547520#64 4096 (by decide)⟩

/-- A range of the frame survives a storage call. -/
theorem DeleteFrame.slot (h : DeleteFrame H S base start own news k g sp cell back cur m)
    (frame : StackFrame S 4096 224 sp)
    (gap : ∀ r ∈ rs, r = callRange sp ∨ Apart r S) (o : Word) (n : Nat)
    (fit : o.toNat + n ≤ 224) :
    H.Owned m (sp + o) n ∧ Clear rs (sp + o) n := by
  have part : Part (sp + o, n) S := frame.slot o n (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  refine ⟨h.work.owned (r := (sp + o, n)) ⟨S, by simp, part⟩, fun r mem => ?_⟩
  rcases gap r mem with rfl | gap
  · refine DisjointRead.atOffsets (dst := 18446744073709547520#64) sp fun i => ?_
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := i.isLt
    dsimp only [callRange]
    omega
  · exact (gap.mono_right part).reads

/-- The words of the frame survive a storage call. -/
theorem DeleteFrame.called {own2 news2 : List (Word × Nat)} {k2 : Nat}
    (h : DeleteFrame H S base start own news k g sp cell back cur m)
    (frame : StackFrame S 4096 224 sp) (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, r = callRange sp ∨ Apart r S) (work : HeapWork H S base heap own2 k2)
    (trail : HeapTrail H [deleteRange sp] start heap news2) :
    DeleteFrame H S base start own2 news2 k2 g sp cell back cur heap := by
  obtain ⟨own1, clear1⟩ := h.slot frame gap 104 120 (by decide)
  obtain ⟨own2, clear2⟩ := h.slot frame gap 0 16 (by decide)
  obtain ⟨own3, clear3⟩ := h.slot frame gap 64 8 (by decide)
  exact ⟨work, trail, h.saved.keeps keep own1 clear1 (by simp [deleteSaved]),
    h.args.keeps keep own2 clear2 (by simp [deleteArgs]), (keep.read own3 clear3).trans h.iter⟩

/-- The facts between two steps, with the new script. -/
structure DeleteMemory (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (mine news : List (Word × Nat)) (k : Nat) (g : Nat → Word) (sp cell back cur data : Word)
    (cap : Nat) (out : List UInt8) (m : Memory) : Prop where
  /-- The frame and the storage. -/
  frame : DeleteFrame H S base start (scriptBlocks data cap ++ mine) news k g sp cell back cur m
  /-- The block of the new script was requested since the start. -/
  known : ∀ b ∈ scriptBlocks data cap, b ∈ news
  /-- The new script. -/
  object : HeapScript m (sp + 72#64) data cap out

/-- The block is not on the stack. -/
theorem DeleteMemory.away
    (h : DeleteMemory H S base start mine news k g sp cell back cur data cap out m)
    (some : 28 < cap) : Apart (data, cap) S :=
  h.frame.work.away _ (by simp [scriptBlocks_some some])

/-- The new script survives stores to other slots. -/
theorem DeleteMemory.move
    (h : DeleteMemory H S base start mine news k g sp cell back cur data cap out m)
    (frame : StackFrame S 4096 224 sp) (keep : Changes (spots sp os) m heap) (loose : Loose os)
    (off : Beside os 72 32) (iter : readLE heap (sp + 64#64) 8 = next) :
    DeleteMemory H S base start mine news k g sp cell back next data cap out heap := by
  refine ⟨h.frame.move frame keep loose iter, h.known, ?_⟩
  have clear := StackBlock.clearSpot sp 72 32 off
  refine h.object.after keep clear ?_
  rcases h.object.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
  · exact fun r mem i lt => clear r mem i (by omega)
  · refine Clear.apart (r := (data, out.length)) fun r mem => ?_
    exact (((h.away some).mono (.head block.fits)).mono_right
      ((deleteSpots sp loose.1 r mem).trans frame.inside)).symm

/-- Stores to the other working slots keep the iterator as well. -/
theorem DeleteMemory.stores
    (h : DeleteMemory H S base start mine news k g sp cell back cur data cap out m)
    (frame : StackFrame S 4096 224 sp) (keep : Changes (spots sp os) m heap) (loose : Loose os)
    (off : Beside os 72 32) (off2 : Beside os 64 8) :
    DeleteMemory H S base start mine news k g sp cell back cur data cap out heap :=
  h.move frame keep loose off ((keep.read (StackBlock.clearSpot sp 64 8 off2)).trans h.frame.iter)

/-- The fields of the object are stored once the block has the bytes. -/
theorem DeleteFrame.publish {a : Word}
    (h : DeleteFrame H S base start ((a, c) :: mine) news k g sp cell back cur m)
    (known : (a, c) ∈ news) (frame : StackFrame S 4096 224 sp)
    (keep : Changes [(sp + 72#64, 32)] m heap)
    (bytes : ShaReply.argument m a (word out.length) = out) (le : out.length ≤ c)
    (some : 28 < c) (small : c < 2 ^ 31) (ptr : readLE heap (sp + 72#64) 8 = a)
    (room : readLE heap (sp + 80#64) 4 = word c)
    (size : readLE heap (sp + 100#64) 4 = word (out.length + 29)) :
    DeleteMemory H S base start mine news k g sp cell back cur a c out heap := by
  have blocks := scriptBlocks_some (data := a) some
  refine ⟨?_, by simp [blocks, known], .inr ⟨some, ?_, ptr, ?_, le, small⟩, ?_⟩
  · rw [blocks]
    exact h.touch frame keep fun r mem => .inl (List.mem_singleton.mp mem ▸ .refl)
  · rwa [BitVec.add_assoc]
  · rwa [BitVec.add_assoc]
  · refine (keep.argument ?_).trans bytes
    rw [Counts.value (by omega)]
    exact Clear.apart (r := (a, out.length)) fun r mem => List.mem_singleton.mp mem ▸
      (((h.work.away _ List.mem_cons_self).mono (.head le)).mono_right
        (frame.slot 72 32 (by decide))).symm

end BtcLean.Impl.ISA.RV64.CoreSpend
