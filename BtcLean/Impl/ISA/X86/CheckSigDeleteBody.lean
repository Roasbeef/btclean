import BtcLean.Impl.ISA.X86.CheckSigDeleteStart
import BtcLean.Impl.ISA.X86.CheckSigStorage

/-!
  # The memory of FindAndDelete between its steps on x86-64

  The scan alternates between its own instructions and storage calls.
  Between any two of them the same facts hold about the blocks in use,
  the saved registers and the two spilled references.

  Checked claims:
  * Stores to the working slots keep all of these facts.
  * So does every storage call.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap start : Memory} {fs sp back site script data cur next : Word}
  {mine news os : List (Word × Nat)} {k n c : Nat} {g q : Nat → Word} {u : State}
  {post : State → Prop}

/-- The whole frame, with the stack below it. -/
def deleteRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 4112, 4304)

/-- What the memory satisfies between two steps. -/
structure DeleteMemory (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (mine news : List (Word × Nat)) (k : Nat) (g : Nat → Word) (sp fs back script cur : Word)
    (m : Memory) : Prop where
  /-- The storage in use. -/
  work : HeapWork H S base m mine k
  /-- The caller's bytes outside the frame are unchanged. -/
  trail : HeapTrail H [deleteRange sp] start m news
  /-- The words that the epilogue reads. -/
  saved : Slots m sp (deleteSaved g (readLE base (fs + 40#64) 8) back)
  /-- The two spilled references. -/
  args : Slots m sp (deleteArgs sp script)
  /-- The iterator. -/
  iter : readLE m (sp + 72#64) 8 = cur

/-- Slots at fixed offsets belong to the frame. -/
theorem deleteFrame (sp : Word) {os : List (Word × Nat)}
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 4112).toNat + o.2 ≤ 4304) :
    ∀ r ∈ spots sp os, Part r (deleteRange sp) := by
  intro r mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  have := Part.offsets (sp := sp) (o := o.1) (b := 18446744073709547504#64) (n := o.2) (k := 4304)
    (by
      have := fit o own
      rwa [show o.1 - 18446744073709547504#64 = o.1 + BitVec.ofNat 64 4112 by
        rw [BitVec.sub_eq_add_neg]; rfl])
  rwa [deleteRange, BitVec.sub_eq_add_neg]

/-- Stores to working slots keep the facts. They may move the iterator. -/
theorem DeleteMemory.move (h : DeleteMemory H S base start mine news k g sp fs back script cur m)
    (frame : StackFrame S 4112 192 sp) (keep : Changes (spots sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 4112).toNat + o.2 ≤ 4304)
    (off : ∀ r ∈ os, ∀ i : Fin 16, r.2 ≤ (16#64 + BitVec.ofNat 64 i.val - r.1).toNat)
    (off2 : ∀ r ∈ os, ∀ i : Fin 72, r.2 ≤ (120#64 + BitVec.ofNat 64 i.val - r.1).toNat)
    (iter : readLE heap (sp + 72#64) 8 = next) :
    DeleteMemory H S base start mine news k g sp fs back script next heap :=
  ⟨frame.changes h.work keep fit,
    h.trail.changes keep (frame.owned h.work fit) fun r mem =>
      ⟨_, by simp, deleteFrame sp fit r mem⟩,
    h.saved.changes keep (lo := 120) (n := 72) (StackBlock.clearSpot sp 120 72 off2)
      (by simp [deleteSaved]),
    h.args.changes keep (lo := 16) (n := 16) (StackBlock.clearSpot sp 16 16 off)
      (by simp [deleteArgs]), iter⟩

/-- Stores to the other working slots keep the iterator as well. -/
theorem DeleteMemory.stores
    (h : DeleteMemory H S base start mine news k g sp fs back script cur m)
    (frame : StackFrame S 4112 192 sp) (keep : Changes (spots sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 4112).toNat + o.2 ≤ 4304)
    (off : ∀ r ∈ os, ∀ i : Fin 16, r.2 ≤ (16#64 + BitVec.ofNat 64 i.val - r.1).toNat)
    (off2 : ∀ r ∈ os, ∀ i : Fin 72, r.2 ≤ (120#64 + BitVec.ofNat 64 i.val - r.1).toNat)
    (off3 : ∀ r ∈ os, ∀ i : Fin 8, r.2 ≤ (72#64 + BitVec.ofNat 64 i.val - r.1).toNat) :
    DeleteMemory H S base start mine news k g sp fs back script cur heap :=
  h.move frame keep fit off off2 ((keep.read (StackBlock.clearSpot sp 72 8 off3)).trans h.iter)

/-- Two slots of one frame are apart if their offsets are. -/
theorem slots_apart (sp : Word) {o z : Word} {n k : Nat}
    (h : ∀ i : Fin k, n ≤ (z + BitVec.ofNat 64 i.val - o).toNat) :
    Apart (sp + o, n) (sp + z, k) :=
  .of_reads (DisjointRead.atOffsets sp h)

/-- Stores to the spilled size, the new object or a block of its own keep
the facts as well. -/
theorem DeleteMemory.touch (h : DeleteMemory H S base start mine news k g sp fs back script cur m)
    (frame : StackFrame S 4112 192 sp) {rs : List (Word × Nat)} (keep : Changes rs m heap)
    (each : ∀ r ∈ rs, Part r (sp + 8#64, 4) ∨ Part r (sp + 80#64, 32) ∨
      ∃ b ∈ mine, b ∈ news ∧ Part r b) :
    DeleteMemory H S base start mine news k g sp fs back script cur heap := by
  have inside (r) (mem : r ∈ rs) : ∃ b ∈ S :: mine, Part r b := by
    rcases each r mem with part | part | ⟨b, own, -, part⟩
    · exact ⟨S, by simp, part.trans (frame.slot 8 4 (by decide))⟩
    · exact ⟨S, by simp, part.trans (frame.slot 80 32 (by decide))⟩
    · exact ⟨b, by simp [own], part⟩
  have frames (o : Word) (n : Nat) (fit : (o + BitVec.ofNat 64 4112).toNat + n ≤ 4304) :
      Part (sp + o, n) (deleteRange sp) :=
    deleteFrame sp (os := [(o, n)]) (by simpa using fit) _ (by simp [spots])
  have clear (o : Word) (n : Nat) (one : Apart (sp + 8#64, 4) (sp + o, n))
      (two : Apart (sp + 80#64, 32) (sp + o, n))
      (fit : (o + BitVec.ofNat 64 4112).toNat + n ≤ 4112 + 192) : Clear rs (sp + o) n := by
    refine Clear.apart (r := (sp + o, n)) fun r mem => ?_
    rcases each r mem with part | part | ⟨b, own, -, part⟩
    · exact one.mono part
    · exact two.mono part
    · exact ((h.work.away b own).mono part).mono_right (frame.slot o n fit)
  refine ⟨h.work.changes keep inside, h.trail.changes keep (fun r mem => h.work.owned
      (inside r mem)) fun r mem => ?_,
    h.saved.changes keep (lo := 120) (n := 72) (clear 120 72 ?_ ?_ (by decide))
      (by simp [deleteSaved]),
    h.args.changes keep (lo := 16) (n := 16) (clear 16 16 ?_ ?_ (by decide))
      (by simp [deleteArgs]),
    (keep.read (clear 72 8 ?_ ?_ (by decide))).trans h.iter⟩
  · rcases each r mem with part | part | ⟨b, -, known, part⟩
    · exact ⟨_, by simp, part.trans (frames 8 4 (by decide))⟩
    · exact ⟨_, by simp, part.trans (frames 80 32 (by decide))⟩
    · exact ⟨b, by simp [known], part⟩
  all_goals exact slots_apart sp (by decide)

/-- The scratch of a call is part of the frame. -/
theorem deleteScratch (sp : Word) : ∃ r ∈ [deleteRange sp], Part (callRange sp) r :=
  ⟨_, by simp, deleteFrame sp (os := [(18446744073709547512#64, 4096)]) (by decide) _
    (by simp [spots, callRange])⟩

/-- The two groups of slots survive a storage call. -/
private theorem DeleteMemory.slots
    (h : DeleteMemory H S base start mine news k g sp fs back script cur m)
    (frame : StackFrame S 4112 192 sp) {rs : List (Word × Nat)} (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, r = callRange sp ∨ Apart r S) :
    Slots heap sp (deleteSaved g (readLE base (fs + 40#64) 8) back) ∧
      Slots heap sp (deleteArgs sp script) ∧ readLE heap (sp + 72#64) 8 = cur := by
  have own (o : Word) (n : Nat) (fit : (o + BitVec.ofNat 64 4112).toNat + n ≤ 4112 + 192) :
      H.Owned m (sp + o) n := h.work.owned (r := (sp + o, n)) ⟨S, by simp, frame.slot o n fit⟩
  refine ⟨?_, ?_, ?_⟩
  · refine h.saved.keeps keep (lo := 120) (n := 72) (own _ _ (by decide)) (fun r mem => ?_)
      (by simp [deleteSaved])
    rcases gap r mem with rfl | gap
    · exact DisjointRead.atOffsets (dst := 18446744073709547512#64) (width := 4096)
        (src := 120) (count := 72) sp (by decide)
    · exact (gap.mono_right (frame.slot 120 72 (by decide))).reads
  · refine h.args.keeps keep (lo := 16) (n := 16) (own _ _ (by decide)) (fun r mem => ?_)
      (by simp [deleteArgs])
    rcases gap r mem with rfl | gap
    · exact DisjointRead.atOffsets (dst := 18446744073709547512#64) (width := 4096)
        (src := 16) (count := 16) sp (by decide)
    · exact (gap.mono_right (frame.slot 16 16 (by decide))).reads
  · refine (keep.read (own _ _ (by decide)) fun r mem => ?_).trans h.iter
    rcases gap r mem with rfl | gap
    · exact DisjointRead.atOffsets (dst := 18446744073709547512#64) (width := 4096)
        (src := 72) (count := 8) sp (by decide)
    · exact (gap.mono_right (frame.slot 72 8 (by decide))).reads

/-- memmove with the count zero. -/
theorem DeleteMemory.slide (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start mine news k g sp fs back script cur u.mem)
    (call : Calling sp fs q m (HeapService.move).base site u) (df : u.directionFlag = false)
    (user : site.toNat < 2 ^ 47) (zero : u.regs 2 = 0)
    (next : ∀ v, CallSite sp fs q site v →
      Changes (spots sp [(18446744073709547512#64, 4096)]) u.mem v.mem →
      DeleteMemory H S base start mine news k g sp fs back script cur v.mem → Served p lib post v) :
    Served p lib post u := by
  refine CheckSig.slide ses frame (by decide) (by decide) call df user h.work h.trail
    (deleteScratch sp) zero fun v site keep _ _ _ => ?_
  have keep : Changes (spots sp [(18446744073709547512#64, 4096)]) u.mem v.mem := keep
  exact next v site keep (h.stores frame keep (by decide) (by decide) (by decide) (by decide))

/-- malloc. -/
theorem DeleteMemory.request (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start mine news (k + 1) g sp fs back script cur u.mem)
    (call : Calling sp fs q m (HeapService.malloc).base site u) (df : u.directionFlag = false)
    (user : site.toNat < 2 ^ 47) (count : u.regs 7 = word n) (pos : 0 < n)
    (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite sp fs q site v → H.Grant [callRange sp] u.mem v.mem n (v.regs 0) →
      DeleteMemory H S base start ((v.regs 0, n) :: mine) ((v.regs 0, n) :: news) k g sp fs back
        script cur v.mem → Served p lib post v) :
    Served p lib post u := by
  refine CheckSig.request ses frame (by decide) (by decide) call df user h.work h.trail
    (deleteScratch sp) count pos limit fun v site grant work trail => ?_
  obtain ⟨saved, args, iter⟩ := h.slots frame grant.keeps (by simp)
  exact next v site grant ⟨work, trail, saved, args, iter⟩

/-- realloc. -/
theorem DeleteMemory.resize (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start ((data, c) :: mine) news (k + 1) g sp fs back script cur u.mem)
    (call : Calling sp fs q m (HeapService.realloc).base site u) (df : u.directionFlag = false)
    (user : site.toNat < 2 ^ 47) (known : (data, c) ∈ news) (block : u.regs 7 = data)
    (count : u.regs 6 = word n) (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite sp fs q site v →
      H.Regrant [callRange sp] u.mem v.mem data c n (v.regs 0) →
      DeleteMemory H S base start ((v.regs 0, n) :: mine) ((v.regs 0, n) :: news) k g sp fs back
        script cur v.mem → Served p lib post v) :
    Served p lib post u := by
  refine CheckSig.resize ses frame (by decide) (by decide) call df user h.work h.trail
    (deleteScratch sp) ⟨(data, c), by simp [known], .refl⟩ block count pos limit
    fun v site grant work trail => ?_
  obtain ⟨saved, args, iter⟩ := h.slots frame grant.keeps
    (by simp [h.work.away _ List.mem_cons_self])
  exact next v site grant ⟨work, trail, saved, args, iter⟩

end BtcLean.Impl.ISA.X86.CheckSig
