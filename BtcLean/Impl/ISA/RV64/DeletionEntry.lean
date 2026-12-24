import BtcLean.Impl.ISA.RV64.DeletionStart

/-!
  # The whole RV64 call of findAndDelete

  The routine checks its stack bound, saves its arguments, allocates a buffer
  as large as the script and enters the removal loop.

  Checked claims:
  * The allocation is asked for the script length.
  * Every run from the entry returns to the caller. The result slice holds
    the script with the pattern removed as the Script rule says.
  * Every protected byte outside the frame area keeps its value.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Script (findAndDelete)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag findReserve findSaved findSaved_frame)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {c : Call} {code pattern : List UInt8}
  {H : GoHeap} {m old heap : Memory} {s : State}

/-- The caller's view after the return. A result as long as the script is the
script slice itself, and a shorter one is a new buffer. -/
structure Answer (p : Permissions) (H : GoHeap) (c : Call) (code result : List UInt8)
    (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = c.sp + 120
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The result is not longer than the script. -/
  short : result.length ≤ code.length
  /-- The result length. -/
  len : t.regs 11 = word result.length
  /-- The result bytes. -/
  bytes : Stored (t.regs 10) result t.mem
  /-- An unchanged script is returned in place, with its capacity. -/
  same : result.length = code.length → t.regs 10 = c.src ∧ t.regs 12 = word c.cap
  /-- A shorter result lies in a new buffer as large as the script. -/
  fresh : result.length < code.length → t.regs 12 = word code.length ∧
    Span p.readable (t.regs 10) code.length ∧ Span p.writable (t.regs 10) code.length ∧
    ∀ i, i < code.length → ¬H.live m (t.regs 10 + BitVec.ofNat 64 i) ∧
      H.live t.mem (t.regs 10 + BitVec.ofNat 64 i)
  /-- At most this buffer was taken from the heap. -/
  grown : H.Grown (H.charge code.length) m t.mem
  /-- Safe bytes that belong to the caller are unchanged. -/
  kept : ∀ x, H.Safe c.sp m x → Spared c x → t.mem x = m x

/-- The spills of the prologue establish the memory facts of the loop. -/
theorem Entry.saved (entry : Entry p c code pattern s)
    (frame : Frame p c code.length pattern.length) :
    Held c code pattern (findSaved s.mem c.sp s.regs) := by
  have framed : Scan.Framed s.mem (findSaved s.mem c.sp s.regs) c.sp 168 := findSaved_frame
  have inner {b : Word} {k : Nat} (away : DisjointRead (c.sp - 8) 176 b k) :
      DisjointRead c.sp 168 b k := by
    have gap := away.storeField 8 168 (by decide)
    rwa [show c.sp - 8 + BitVec.ofNat 64 8 = c.sp from BitVec.sub_add_cancel _ 8] at gap
  exact {
    script := fun i hi => (framed.byte (inner frame.scriptAway) hi).trans (entry.bytes i hi)
    push := fun i hi => (framed.byte (inner frame.patternAway) hi).trans (entry.push i hi)
    link := by
      have first : readLE (findSaved s.mem c.sp s.regs) (c.sp + 0) 8 = s.regs 1 := by
        rw [findSaved]
        repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
        exact Scan.read_eight _ _ _
      rw [← entry.back, ← first]
      exact congrArg (readLE _ · 8) (BitVec.add_zero _).symm
    srcSlot := by
      rw [← entry.slice.1, findSaved]
      repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight _ _ _
    sizeSlot := by
      rw [← entry.slice.2.1, findSaved]
      repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight _ _ _
    capSlot := by
      rw [← entry.slice.2.2, findSaved]
      exact Scan.read_eight _ _ _
    ptrSlot := by
      rw [← entry.needle.1, findSaved]
      repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight _ _ _
    widthSlot := by
      rw [← entry.needle.2, findSaved]
      repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight _ _ _
    guard := by rw [framed _ _ (inner frame.guardAway)]; exact entry.guard
    flag := by
      have same := framed.byte (inner frame.flagAway) (i := 0) (by decide)
      rw [show vectorFlag + word 0 = vectorFlag from BitVec.add_zero _] at same
      exact same.trans entry.flag
    loaded := fun t mem => framed.mapped (codeApart frame.spills (frame.code t mem).2)
      (entry.loaded t (List.mem_append_left _ mem)) }

/-- From the entry to the allocation call. -/
theorem Entry.request (entry : Entry p c code pattern s)
    (frame : Frame p c code.length pattern.length) :
    CheckedArrives p s fun t =>
      SliceCall p code.length t ∧ t.regs 1 = btcdRV64FindAndDeleteBase + 84 ∧ t.regs 2 = c.sp ∧
      t.regs 27 = c.thread ∧ t.mem = findSaved s.mem c.sp s.regs := by
  have text := frame.code (btcdRV64FindAndDeleteBase, btcdRV64FindAndDelete) (by simp [texts])
  have image := entry.loaded (btcdRV64FindAndDeleteBase, btcdRV64FindAndDelete)
    (by simp [texts])
  have wide := frame.write.1
  have low := entry.guard
  have area := c.sp.isLt
  have positive : s.regs 14 ≠ 0 := by
    intro zero
    have value := congrArg BitVec.toNat (entry.needle.2.symm.trans zero)
    have width := frame.small.2
    rw [word_value (by omega)] at value
    exact absurd value frame.positive.ne'
  obtain ⟨u, path, pc, link, sp, g, type, empty, size, mem⟩ :=
    findReserve (r := s.regs) (sp := c.sp) image text
      (codeApart frame.spills text.2) frame.spills frame.aligned entry.stack
      (by rw [entry.thread]; exact frame.guard)
      (by
        rw [entry.thread, entry.stack]
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at wide ⊢
        omega) positive
  rw [← entry.pc] at path
  have framed : Scan.Framed s.mem u.mem c.sp 168 := by rw [mem]; exact findSaved_frame
  have loaded (t : Word × Array (BitVec 8)) (inside : t ∈ allocTexts) : Mapped t.1 t.2 u.mem :=
    framed.mapped (codeApart frame.spills (entry.exec t inside).2)
      (entry.loaded t (List.mem_append_right _ inside))
  have jump : CheckedArrives p ⟨btcdRV64MakeSliceTrampolineBase, u.regs, u.mem⟩ (fun t =>
      t.pc = btcdRV64MakeSliceBase ∧ t.regs 1 = u.regs 1 ∧ t.regs 2 = u.regs 2 ∧
      t.regs 27 = u.regs 27 ∧ t.regs 10 = u.regs 10 ∧ t.regs 11 = u.regs 11 ∧
      t.regs 12 = u.regs 12 ∧ t.mem = u.mem) := by
    have mapped := loaded (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline)
      (by simp [allocTexts])
    have ex := entry.exec (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline)
      (by simp [allocTexts])
    rv_block mapped
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← pc] at jump
  obtain ⟨t, last, at', link', sp', g', type', empty', size', same⟩ := jump
  have gap := entry.type.2.2.storeField 8 168 (by decide)
  rw [show c.sp - 8 + BitVec.ofNat 64 8 = c.sp from BitVec.sub_add_cancel _ 8] at gap
  exact ⟨t, path.trans last,
    { pc := at'
      loaded := by
        rw [same]
        exact loaded (btcdRV64MakeSliceBase, btcdRV64MakeSlice) (by simp [allocTexts])
      even := by rw [link', link]; decide
      type := ⟨type'.trans type, by rw [same]; exact framed.mapped gap entry.type.1⟩
      read := entry.type.2.1
      empty := empty'.trans empty
      size := ⟨size'.trans (size.trans entry.slice.2.1), by have := frame.small.1; omega⟩ },
    link'.trans link, sp'.trans sp, g'.trans (g.trans entry.thread), same.trans mem⟩

/-- The return of the allocation enters the loop with an empty output. -/
theorem enterLoop {c : Site} (held : Held c.toCall code pattern s.mem)
    (fits : Fits p c code.length pattern.length)
    (pc : s.pc = btcdRV64FindAndDeleteBase + 84) (stack : s.regs 2 = c.sp)
    (thread : s.regs 27 = c.thread) (dst : s.regs 10 = c.dst) :
    CheckedArrives p s (Head c code pattern s.mem 0 0 [] false) := by
  have mapped := held.main
  have ex := main_code fits
  have run : CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 84, s.regs, s.mem⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase + 122 ∧ t.regs 2 = c.sp ∧ t.regs 27 = c.thread ∧
      t.regs 5 = 0 ∧ t.regs 6 = 0 ∧ t.regs 7 = word code.length ∧ t.regs 8 = 0 ∧
      t.regs 9 = 0 ∧ t.regs 10 = c.dst ∧ t.mem = s.mem) := by
    rv_block mapped
    rw [stack, held.sizeSlot]
    exact ⟨Spend.rvSlot fits.slots fits.aligned (by decide) (by decide) (by decide),
      _, .refl, rfl, stack, thread, rfl, rfl, rfl, rfl, rfl, dst, rfl⟩
  rw [← pc] at run
  obtain ⟨t, path, at', sp, g, pos, cut, room, len, flag, ptr, mem⟩ := run
  exact ⟨t, path, {
    writes := by rw [mem]; exact .refl
    stack := sp
    thread := g
    stored := fun i hi => absurd hi (Nat.not_lt_zero i)
    plan := .start (List.length_pos_iff.mp fits.positive)
    pc := at'
    posAt := pos
    cutAt := cut
    roomAt := room
    lenAt := len
    flagAt := flag
    dstAt := ptr }⟩

/-- Every run of findAndDelete returns the script without the occurrences of
the pattern. -/
theorem findAndDelete_run (entry : Entry p c code pattern s)
    (frame : Frame p c code.length pattern.length)
    (owned : Owned H s.mem c code.length pattern.length) (moves : Moves p lib)
    (alloc : Allocates p lib H) :
    Served p lib (Answer p H c code (findAndDelete code pattern) s.mem) s := by
  refine Served.block (entry.request frame) fun u ⟨call, link, sp, g, mem⟩ => ?_
  have spill (x : Word) (off : Spared c x) : u.mem x = s.mem x := by
    rw [mem]
    refine findSaved_writes x fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · have low := off.1
      have bound := c.sp.isLt
      have range := x.isLt
      simp only [BitVec.toNat_sub, BitVec.reduceToNat] at low ⊢
      omega
    exact off.2
  have before : H.Grown 0 s.mem u.mem :=
    .plain fun x mine => spill x (.outer (owned.records x mine))
  refine alloc.run call (by have := before.room; have := owned.room; omega) fun v reply => ?_
  have pc : v.pc = btcdRV64FindAndDeleteBase + 84 := reply.pc.trans link
  have safe {x : Word} (h : H.Safe c.sp s.mem x) : v.mem x = u.mem x :=
    reply.kept x (by rw [sp]; exact h.grown before)
  have fresh : ∀ i, i < code.length → ¬H.live s.mem (v.regs 10 + BitVec.ofNat 64 i) :=
    fun i hi old => reply.fresh i hi (before.live _ old)
  have own' {b : Word} {k : Nat} (h : Span (H.Safe c.sp s.mem) b k) :
      DisjointRead (v.regs 10) code.length b k :=
    GoHeap.free_apart fresh (h.mono fun _ safe => safe.live)
  have fits : Fits p { c with dst := v.regs 10 } code.length pattern.length :=
    { frame with
      output := reply.write
      buffer := GoHeap.free_apart fresh owned.area
      scriptApart := own' owned.script
      patternApart := own' owned.pattern
      guardApart := own' owned.guard
      flagApart := by
        refine own' ⟨by decide, fun i hi => ?_⟩
        obtain rfl : i = 0 := by omega
        rw [show vectorFlag + BitVec.ofNat 64 0 = vectorFlag from BitVec.add_zero _]
        exact owned.flag }
  have held : Held c code pattern v.mem := by
    have saved := entry.saved frame
    rw [← mem] at saved
    exact saved.kept (fun _ => safe) owned
  refine Served.block (enterLoop (c := { c with dst := v.regs 10 }) held fits pc
    (reply.stack.trans sp) (reply.thread.trans g) rfl) fun w head => ?_
  refine (head.returned moves fits held).mono fun t done => ?_
  have spare (x : Word) (used : H.live s.mem x) (gap : Spared c x) :
      t.mem x = v.mem x := by
    refine done.writes x fun r mem => ?_
    have bound := c.sp.isLt
    have range := x.isLt
    simp only [Site.writes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact le_trans (show 8 ≤ 128 by decide) gap.1
    · have low := gap.1
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at low ⊢
      omega
    by_contra! inside
    have bad := fresh _ inside
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
    exact bad used
  have quiet : H.Grown 0 v.mem t.mem := .plain fun x mine =>
    spare x (H.self _ x mine) (.outer (owned.records x mine))
  exact {
    pc := done.pc
    stack := done.stack
    thread := done.thread
    short := done.short
    len := done.len
    bytes := done.bytes
    same := fun eq => by
      have ptr := done.ptr
      have cap := done.cap
      rw [ite_eq_left eq] at ptr cap
      exact ⟨ptr, cap⟩
    fresh := fun lt => by
      have ptr := done.ptr
      have cap := done.cap
      rw [ite_eq_right lt.ne] at ptr cap
      rw [ptr]
      exact ⟨cap, reply.read, reply.write, fun i hi =>
        ⟨fresh i hi, quiet.live _ (reply.live i hi)⟩⟩
    grown := by simpa using (before.trans reply.grown).trans quiet
    kept := fun x live gap => (spare x live.live gap).trans ((safe live).trans (spill x gap)) }

end BtcLean.Impl.ISA.RV64.Deletion
