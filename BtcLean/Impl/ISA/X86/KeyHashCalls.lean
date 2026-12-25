import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.X86.GoCopies
import BtcLean.Impl.ISA.X86.HashRoutine

/-!
  # The runtime calls of payToPubKeyHashScript on x86-64

  The function appends the parts of the P2PKH script to Go slices. The compiler
  puts the last slice into the frame of the function and moves it to the heap
  before the return. These calls belong to the Go runtime. This module states
  their contracts for the sizes of this function.

  Checked claims:
  * A routine continues after each call with the new slice.
-/

namespace BtcLean.Impl.ISA.X86.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- growslice moves a full slice of three bytes to an array with room for 24. -/
def GrowsHeader (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 48 btcdAMD64GrowSliceBase btcdAMD64GrowSlice I start s →
    s.regs 3 = 23 → s.regs 1 = 3 → s.regs 7 = 20 → s.regs 6 = btcdAMD64ByteTypeBase →
    Constant p I s.mem (btcdAMD64ByteTypeBase, btcdAMD64ByteType) →
    Source p H ⟨s.regs 4, depth, 48⟩ s.mem (s.regs 0) 3 → H.charge 24 ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 3 = 23 ∧ t.regs 1 = 24 ∧
      New p H (t.regs 0) 24 s.mem t.mem ∧
      (∀ i, i < 3 → t.mem (t.regs 0 + word i) = s.mem (s.regs 0 + word i)) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 40)] (H.charge 24) s.mem t.mem

/-- growsliceBuf moves the first 23 bytes of an array to the given buffer of
32 bytes. -/
def GrowsBuffer (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State) (off : Nat),
    GoEnter p H depth (off + 32) btcdAMD64GrowSliceBufBase btcdAMD64GrowSliceBuf I start s →
    s.regs 3 = 25 → s.regs 1 = 24 → s.regs 7 = 2 → s.regs 6 = btcdAMD64ByteTypeBase →
    s.regs 8 = s.regs 4 + word off → s.regs 9 = 32 → 64 ≤ off →
    Constant p I s.mem (btcdAMD64ByteTypeBase, btcdAMD64ByteType) →
    Source p H ⟨s.regs 4, depth, off + 32⟩ s.mem (s.regs 0) 24 →
    Answers lib s fun t => Back s t ∧ t.regs 0 = s.regs 4 + word off ∧ t.regs 3 = 25 ∧
      t.regs 1 = 32 ∧
      (∀ i, i < 23 → t.mem (s.regs 4 + word off + word i) = s.mem (s.regs 0 + word i)) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 56), (s.regs 4 + word off, 32)] 0
        s.mem t.mem

/-- moveSliceNoScan copies a slice of 25 bytes with room for 32 from the frame
to the heap. -/
def MovesSlice (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State) (off : Nat),
    GoEnter p H depth (off + 32) btcdAMD64MoveSliceNoScanBase btcdAMD64MoveSliceNoScan I start s →
    s.regs 0 = 1 → s.regs 3 = s.regs 4 + word off → s.regs 1 = 25 → s.regs 7 = 32 →
    40 ≤ off → H.charge 32 ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 3 = 25 ∧ t.regs 1 = 32 ∧
      New p H (t.regs 0) 32 s.mem t.mem ∧
      (∀ i, i < 25 → t.mem (t.regs 0 + word i) = s.mem (s.regs 4 + word off + word i)) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 32)] (H.charge 32) s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret old : Word}
  {depth d cost off : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
  {u : State} {post : State → Prop}

/-- The constant is still loaded at the entry of a callee. -/
theorem desc_at {t : Word × Array (BitVec 8)} (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters old ret sp g m u) (some' : 8 ≤ depth) (desc : Constant p I start t) :
    Constant p I u.mem t := ⟨desc.1, desc.2.1, desc.now (at_.frame h.frame some')⟩

/-- A place of the frame, as the callee sees it. -/
theorem frame_place (at_ : Enters old ret sp g m u) (off : Nat) :
    u.regs 4 + word (off + 8) = sp + word off := by
  rw [Nat.add_comm, word, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact congrArg (· + _) at_.up

/-- A CALL does not change the frame. -/
theorem frame_byte (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters old ret sp g m u) (some' : 8 ≤ depth) {off i k : Nat} (fits : off + k ≤ L.top)
    (lt : i < k) : u.mem (sp + word off + word i) = m (sp + word off + word i) :=
  (at_.hidden h.frame some').kept _ ((h.frame.slot fits).2 i lt) nofun

/-- A routine appends to a slice of three bytes. -/
theorem grow_header (grows : GrowsHeader p lib H d)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64GrowSliceBase ret sp g m u)
    (text : Linked p I start (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice))
    (deep : 8 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (desc : Constant p I start (btcdAMD64ByteTypeBase, btcdAMD64ByteType)) (at0 : u.regs 0 = old)
    (size : u.regs 3 = 23 ∧ u.regs 1 = 3 ∧ u.regs 7 = 20) (type : u.regs 6 = btcdAMD64ByteTypeBase)
    (source : Source p H ⟨sp, depth, L.top⟩ m old 3)
    (room : cost + H.charge 24 ≤ H.room first)
    (avoid : Avoid l [(0, 40)] L.top) (fits : 40 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge 24) t.mem →
      t.regs 3 = 23 → t.regs 1 = 24 → New p H (t.regs 0) 24 m t.mem →
      (∀ i, i < 3 → t.mem (t.regs 0 + word i) = m (old + word i)) → Served p lib post t) :
    Served p lib post u := by
  subst at0
  have some' : 8 ≤ depth := by omega
  have slots : 48 ≤ 8 + L.top := by unfold Layout.top; omega
  have hidden := at_.hidden h.frame some'
  have same := (h.rebase.entered at_ some').same source
  refine (grows I start u (at_.enter h.frame text deep slots canonical)
    size.1 size.2.1 size.2.2 type (desc_at h at_ some' desc) (h.passes at_ deep slots source) (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).run fun t ⟨back, t3, t1, new, copied, effect⟩ => ?_
  exact next t (at_.back back) (h.called at_ some' effect avoid fits) t3 t1
    (new.before hidden.grown) fun i lt => (copied i lt).trans (same i lt)

/-- A routine moves a slice to the buffer at the offset `off` of its frame. -/
theorem grow_buffer (grows : GrowsBuffer p lib H d)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64GrowSliceBufBase ret sp g m u)
    (text : Linked p I start (btcdAMD64GrowSliceBufBase, btcdAMD64GrowSliceBuf))
    (deep : 8 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (desc : Constant p I start (btcdAMD64ByteTypeBase, btcdAMD64ByteType)) (at0 : u.regs 0 = old)
    (size : u.regs 3 = 25 ∧ u.regs 1 = 24 ∧ u.regs 7 = 2) (type : u.regs 6 = btcdAMD64ByteTypeBase)
    (buffer : u.regs 8 = sp + word off ∧ u.regs 9 = 32)
    (source : Source p H ⟨sp, depth, L.top⟩ m old 24)
    (avoid : Avoid l [(0, 56), (off, 32)] L.top) (fits : 56 ≤ off ∧ off + 32 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t → Kept p H L sp g depth I start first l cost t.mem →
      t.regs 0 = sp + word off → t.regs 3 = 25 → t.regs 1 = 32 →
      (∀ i, i < 23 → t.mem (sp + word off + word i) = m (old + word i)) → Served p lib post t) :
    Served p lib post u := by
  subst at0
  have some' : 8 ≤ depth := by omega
  have slots : off + 8 + 32 ≤ 8 + L.top := by unfold Layout.top; omega
  have same := (h.rebase.entered at_ some').same source
  have place := frame_place at_ off
  refine (grows I start u (off + 8) (at_.enter h.frame text deep slots canonical)
    size.1 size.2.1 size.2.2 type (buffer.1.trans place.symm) buffer.2 (by omega)
    (desc_at h at_ some' desc) (h.passes at_ deep slots source)).run
    fun t ⟨back, t0, t3, t1, copied, effect⟩ => ?_
  rw [place] at t0 copied effect
  have e := at_.effect (qs := [(sp, 56), (sp + word off, 32)]) h.frame some' effect
    fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .inr ⟨_, .head _, by rw [at_.up]; exact .refl _⟩
      exact .inr ⟨_, .tail _ (.head _), .refl _⟩
  have after := h.step (rs := [(0, 56), (off, 32)]) (by simpa [word] using e) avoid
    fun r mem => ?_
  · rw [Nat.add_zero] at after
    exact next t (at_.back back) after t0 t3 t1 fun i lt => (copied i lt).trans (same i (by omega))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl (by dsimp only; omega)
  exact .inl fits.2

/-- A routine moves a slice of its frame to the heap. -/
theorem move_slice (moves : MovesSlice p lib H d)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64MoveSliceNoScanBase ret sp g m u)
    (text : Linked p I start (btcdAMD64MoveSliceNoScanBase, btcdAMD64MoveSliceNoScan))
    (deep : 8 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (args : u.regs 0 = 1 ∧ u.regs 3 = sp + word off ∧ u.regs 1 = 25 ∧ u.regs 7 = 32)
    (room : cost + H.charge 32 ≤ H.room first)
    (avoid : Avoid l [(0, 32)] L.top) (fits : 32 ≤ off ∧ off + 32 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge 32) t.mem →
      t.regs 3 = 25 → t.regs 1 = 32 → New p H (t.regs 0) 32 m t.mem →
      (∀ i, i < 25 → t.mem (t.regs 0 + word i) = m (sp + word off + word i)) →
      Served p lib post t) : Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  have slots : off + 8 + 32 ≤ 8 + L.top := by unfold Layout.top; omega
  have hidden := at_.hidden h.frame some'
  have place := frame_place at_ off
  refine (moves I start u (off + 8) (at_.enter h.frame text deep slots canonical)
    args.1 (args.2.1.trans place.symm) args.2.2.1 args.2.2.2 (by omega) (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).run fun t ⟨back, t3, t1, new, copied, effect⟩ => ?_
  rw [place] at copied
  exact next t (at_.back back) (h.called at_ some' effect avoid (by omega)) t3 t1
    (new.before hidden.grown) fun i lt => (copied i lt).trans
      (frame_byte h at_ some' (k := 32) (by unfold Layout.top; omega) (by omega))

end BtcLean.Impl.ISA.X86.KeyHash
