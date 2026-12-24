import BtcLean.Impl.ISA.RV64.SeparatorScan
import BtcLean.Impl.ISA.RV64.EngineTokenizer

/-!
  # The whole RV64 call of removeOpcodeRaw

  The routine returns an empty script at once. Otherwise it saves its
  arguments, clears a tokenizer record, sets it to the script and enters the
  loop.

  Checked claims:
  * The first loop state stands at offset zero with no output.
  * Every run from the entry returns to the caller. The result slice holds
    the script without OP_CODESEPARATOR as the Script rule says, for every
    script that parses.
  * Every protected byte outside the stack area keeps its value.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Deletion (Stored word_value)
open BtcLean.Impl.ISA.Spend (Parses)
open BtcLean.Script.Sighash (removeCodeSeparators)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call}
  {code : List UInt8} {m heap : Memory} {r : Nat → Word} {sp back : Word} {s t : State}

/-- The registers and memory at the entry. -/
structure Entry (c : Call) (code : List UInt8) (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64RemoveOpcodeRawBase
  /-- The return link. -/
  back : s.regs 1 = c.back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = c.sp + 192
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The script slice. -/
  slice : s.regs 10 = c.src ∧ s.regs 11 = word code.length ∧ s.regs 12 = word c.cap
  /-- The opcode argument is OP_CODESEPARATOR as a signed byte. -/
  op : s.regs 13 = -85
  /-- The script bytes. -/
  bytes : ∀ i (hi : i < code.length), s.mem (c.src + word i) = code[i].toBitVec
  /-- The stack has room for the routine and the tokenizer. -/
  guard : (readLE s.mem (c.thread + 16) 8).toNat < c.sp.toNat
  /-- The opcode tables hold their initial values. -/
  tables : LiveTables s.mem btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The write barrier is off. -/
  barrier : readLE s.mem btcdRV64Barrier 4 = 0
  /-- The descriptor of the byte type is loaded. -/
  type : Mapped btcdRV64ByteTypeBase btcdRV64ByteType s.mem
  /-- All linked code is loaded. -/
  loaded : ∀ t ∈ texts, Mapped t.1 t.2 s.mem

/-- An empty script is returned at once. -/
theorem emptyReturn
    (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (safe : DisjointRead sp 225 btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (write : Span p.writable sp 225) (read : Span p.readable sp 225) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 192) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2 + -64).toNat)
    (link : r 1 = back) (even : back &&& ~~~1 = back) (none : r 11 = 0) :
    RunToRet (some p) ⟨btcdRV64RemoveOpcodeRawBase, r, m⟩ (fun t =>
      t.pc = back ∧ t.regs 2 = sp + 192 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
      t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.mem = storeLE 8 (storeLE 8 m (sp + 0) (r 1)) (sp + 200) (r 10)) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64RemoveOpcodeRawBase
      btcdRV64RemoveOpcodeRaw.size) := Need.some.mpr ex
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block saved
  simp only [BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := saved.afterStore 8 (r 10) (safe.storeField 200 8 (by decide))
  rv_block saved
  rw [ite_eq_left (by rw [none]; decide)]
  rv_block saved
  rw [DisjointRead.read_field _ _ (200#64) (0#64) _ _ _ (by decide), Scan.read_eight, link, even]
  simp only [BitVec.add_zero, BitVec.zero_add]
  exact ⟨⟨aligned, by simpa using read.field 0 8 (by decide)⟩,
    trivial, trivial, trivial, trivial, trivial, trivial, rfl⟩

/-- The record receives the script header, and the loop starts with nil
output and a zero boundary. -/
theorem recordSetup
    (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (safe : DisjointRead sp 225 btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (write : Span p.writable sp 225) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64RemoveOpcodeRawBase + 112, r, m⟩ (fun t =>
      t.pc = btcdRV64RemoveOpcodeRawBase + 158 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = r 5 ∧ t.regs 6 = 0 ∧ t.regs 7 = 0 ∧
      t.mem = stripInit m sp (r 10) (r 11) (r 12)) := by
  iterate 3
    rv_block mapped
    simp only [top, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have ready := mapped.afterStore 4 (-1) (safe.storeField 120 4 (by decide))
  rv_block ready
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

/-- The memory at the first loop state. -/
def prepared (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  stripInit (storeLE 88 (stripSaved m sp r) (sp + 88) 0) sp (r 10) (r 11) (r 12)

/-- The prologue writes only the frame and the argument slots. -/
theorem prepared_frame : Scan.Framed m (prepared m sp r) sp 225 := by
  unfold prepared stripInit
  iterate 5 apply Scan.Framed.write (by decide)
  exact stripSaved_frame

/-- It leaves the caller's link slot alone. -/
theorem prepared_writes : Changes [(sp, 192), (sp + 200, 25)] m (prepared m sp r) := by
  have low {k off : Nat} (fits : off + k ≤ 192) (m : Memory) (v : Word) :
      Changes [(sp, 192), (sp + 200, 25)] m (storeLE k m (sp + BitVec.ofNat 64 off) v) :=
    .store (by simp) fits rfl _ _
  have high {k off : Nat} (fits : off + k ≤ 25) (m : Memory) (v : Word) :
      Changes [(sp, 192), (sp + 200, 25)] m (storeLE k m (sp + 200 + BitVec.ofNat 64 off) v) :=
    .store (by simp) fits rfl _ _
  have saved : Changes [(sp, 192), (sp + 200, 25)] m (stripSaved m sp r) := by
    have a := low (off := 0) (k := 8) (by decide) m (r 1)
    have b := a.trans (high (off := 0) (k := 8) (by decide) _ (r 10))
    have c := b.trans (high (off := 24) (k := 1) (by decide) _ (r 13))
    have d := c.trans (high (off := 16) (k := 8) (by decide) _ (r 12))
    have e := d.trans (high (off := 8) (k := 8) (by decide) _ (r 11))
    have f := e.trans (high (off := 0) (k := 8) (by decide) _ (r 10))
    simpa only [stripSaved, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using f
  unfold prepared stripInit
  exact (((saved.trans (low (off := 88) (k := 88) (by decide) _ _)).trans
    (low (off := 88) (k := 8) (by decide) _ _)).trans
    (low (off := 96) (k := 8) (by decide) _ _)).trans
    (low (off := 104) (k := 8) (by decide) _ _) |>.trans (low (off := 120) (k := 4) (by decide) _ _)

/-- The record holds the script header at offset zero. -/
theorem prepared_fresh : Scan.Fresh (prepared m sp r) (sp + 88) (r 10) (r 11) (r 12) := by
  have fresh := tokenizer_fresh (stripSaved m sp r) (sp - 88) (r 10) (r 11) (r 12)
  simp only [prepared, stripInit, tokenizer, tokenFields,
    BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat] at fresh ⊢
  exact fresh

/-- The saved arguments survive the setup of the record. -/
theorem prepared_slots (link : r 1 = back) (op : r 13 = -85) :
    readLE (prepared m sp r) sp 8 = back ∧ readLE (prepared m sp r) (sp + 200) 8 = r 10 ∧
    readLE (prepared m sp r) (sp + 208) 8 = r 11 ∧
    readLE (prepared m sp r) (sp + 216) 8 = r 12 ∧
    readLE (prepared m sp r) (sp + 224) 1 = 171 := by
  have first : readLE (prepared m sp r) (sp + 0) 8 = back := by
    unfold prepared stripInit stripSaved
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    rw [Scan.read_eight, link]
  refine ⟨by simpa using first, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold prepared stripInit stripSaved
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  · exact Scan.read_eight _ _ _
  · exact Scan.read_eight _ _ _
  · exact Scan.read_eight _ _ _
  rw [readByte, op]
  simp [storeLE]

/-- The stack bound also admits the check on entry. -/
private theorem Entry.bound (entry : Entry c code s) (frame : Frame p c code.length) :
    (readLE s.mem (s.regs 27 + 16) 8).toNat < (s.regs 2 + -64).toNat := by
  have low := entry.guard
  have wide := (Frame.whole frame.write).1
  have area := c.sp.isLt
  rw [entry.thread, entry.stack, BitVec.add_assoc]
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, BitVec.toNat_add, BitVec.reduceToNat]
  omega

/-- A change of the frame and the argument slots spares the other inputs. -/
private theorem off_frame {x : Word} (off : c.Off x) : 225 ≤ (x - c.sp).toNat := by
  unfold Call.Off at off
  have bound := c.sp.isLt
  have place := x.isLt
  simp only [BitVec.toNat_sub, BitVec.reduceToNat] at off ⊢
  omega

/-- The prologue does not write a byte that belongs to the caller. -/
private theorem spared_prologue {x : Word} (off : c.Spared x) :
    Outside [(c.sp, 192), (c.sp + 200, 25)] x := by
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have low := off.1
    have bound := c.sp.isLt
    have place := x.isLt
    simp only [BitVec.toNat_sub, BitVec.reduceToNat] at low ⊢
    omega
  exact off.2

/-- The memory facts hold in the first loop state. -/
private theorem Entry.held (entry : Entry c code s) (frame : Frame p c code.length) :
    Held c code (prepared s.mem c.sp s.regs) := by
  have writes : Changes [(c.sp, 225)] s.mem (prepared s.mem c.sp s.regs) :=
    Changes.framed prepared_frame (List.mem_singleton_self _)
  have wide {b : Word} {k : Nat} (h : Span c.Off b k) : Span (Outside [(c.sp, 225)]) b k :=
    h.mono fun x off r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact off_frame off
  have away := frame.away
  obtain ⟨link, src, size, cap, op⟩ := prepared_slots (m := s.mem) (sp := c.sp) entry.back entry.op
  exact {
    script := fun i hi => (writes _ ((wide away.script).2 i hi)).trans (entry.bytes i hi)
    link := link
    srcSlot := src.trans entry.slice.1
    sizeSlot := size.trans entry.slice.2.1
    capSlot := cap.trans entry.slice.2.2
    opSlot := op
    guard := by rw [read_kept writes (wide away.guard)]; exact entry.guard
    tables := tables_kept writes (wide away.slot) (wide away.records) (wide away.hits) entry.tables
    barrier := (read_kept writes (wide away.barrier)).trans entry.barrier
    type := fun i hi => (writes _ ((wide away.type).2 i hi)).trans (entry.type i hi)
    loaded := fun t mem i hi => (writes _ ((wide ⟨(frame.code t mem).2.1,
      fun j hj => frame.codeAway mem j hj⟩).2 i hi)).trans (entry.loaded t mem i hi) }

/-- The prologue reaches the first loop state. -/
private theorem Entry.head (entry : Entry c code s) (frame : Frame p c code.length)
    (owned : Owned H s.mem c code.length) (some : code ≠ []) (parses : Parses code) :
    CheckedArrives p s (Head p H c code s.mem 0 [] false 0) := by
  have mapped := entry.loaded (btcdRV64RemoveOpcodeRawBase, btcdRV64RemoveOpcodeRaw)
    (by simp [texts])
  have ex := frame.text
  have safe := frame.main
  have write := Frame.whole frame.write
  have small := frame.small
  have positive := List.length_pos_iff.mpr some
  obtain ⟨b, first, pc, top, g, mem, ptr, len, cap⟩ :=
    stripSave (r := s.regs) mapped ex safe write frame.aligned entry.stack
      (by rw [entry.thread]; exact ⟨frame.guardAligned, frame.reads.guard⟩) (entry.bound frame)
      (by
        rw [entry.slice.2.1]
        intro zero
        have value := congrArg BitVec.toNat zero
        rw [word_value (by omega)] at value
        exact absurd value positive.ne')
  rw [← entry.pc] at first
  have saved : Scan.Framed s.mem b.mem c.sp 225 := by rw [mem]; exact stripSaved_frame
  obtain ⟨d, clear, loc, regs, heap⟩ :=
    stripClear (r := b.regs) (saved.mapped safe mapped) ex safe write frame.aligned top
  rw [← pc] at clear
  have cleared : Scan.Framed s.mem d.mem c.sp 225 := by
    rw [heap]
    exact Scan.Framed.write (by decide) saved
  obtain ⟨t, fields, next, stack, thread, tok, last, nil, init⟩ :=
    recordSetup (r := d.regs) (cleared.mapped safe mapped) ex safe write frame.aligned
      (by rw [regs]; exact top)
  rw [← loc] at fields
  have state : t.mem = prepared s.mem c.sp s.regs := by
    rw [init, heap, mem, regs]
    simp (config := { decide := true }) only [put, ↓reduceIte, ptr, len, cap]
    rfl
  have held := entry.held frame
  rw [← state] at held
  have fresh := prepared_fresh (m := s.mem) (sp := c.sp) (r := s.regs)
  rw [← state, entry.slice.1, entry.slice.2.1, entry.slice.2.2] at fresh
  have framed : Scan.Framed s.mem t.mem c.sp 225 := by rw [state]; exact prepared_frame
  have away := frame.away
  have gap {a : Word} {k : Nat} (h : Span c.Off a k) : DisjointRead c.sp 225 a k :=
    fun i hi => off_frame (h.2 i hi)
  refine ⟨t, (first.trans clear).trans fields, {
    stack := stack
    thread := by rw [thread, regs]; exact g.trans entry.thread
    held := held
    kept := fun x _ off => by rw [state]; exact prepared_writes x (spared_prologue off)
    output := ⟨by simp, nofun, nofun, nofun, nofun, .plain fun x mine =>
      Changes.framed framed (List.mem_singleton_self (c.sp, 225)) x fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact off_frame (owned.records x mine), nofun⟩
    plan := .start parses
    pc := next
    input := fresh.input framed ⟨gap away.script, gap away.slot, gap away.records, gap away.hits⟩
      (gap away.barrier) entry.barrier entry.bytes entry.tables
    tok := by rw [tok, regs]; rfl
    last := last
    bufAt := nil
    capAt := nofun
    lenAt := nofun }⟩

/-- Every run of removeOpcodeRaw returns the script without its separators. -/
theorem removeSeparators_run (entry : Entry c code s) (parses : Parses code)
    (frame : Frame p c code.length) (owned : Owned H s.mem c code.length) (moves : Moves p lib)
    (alloc : Allocates p lib H) :
    Served p lib (Answer p H c code (removeCodeSeparators code) s.mem) s := by
  by_cases empty : code = []
  · subst empty
    have back := emptyReturn (r := s.regs) (entry.loaded (btcdRV64RemoveOpcodeRawBase,
      btcdRV64RemoveOpcodeRaw) (by simp [texts])) frame.text frame.main
      (Frame.whole frame.write) (Frame.whole frame.read) frame.aligned entry.stack
      (by rw [entry.thread]; exact ⟨frame.guardAligned, frame.reads.guard⟩) (entry.bound frame)
      entry.back frame.even entry.slice.2.1
    rw [← entry.pc] at back
    obtain ⟨_, t, path, _, step, pc, sp, g, ptr, len, cap, mem⟩ := back
    refine .code (path.tail step) (.done ?_)
    have framed : Scan.Framed s.mem t.mem c.sp 225 := by
      rw [mem]
      iterate 2 apply Scan.Framed.write (by decide)
      exact fun _ _ _ => rfl
    rw [removeCodeSeparators]
    exact {
      pc := pc
      stack := sp
      thread := g.trans entry.thread
      short := le_rfl
      len := len.trans entry.slice.2.1
      bytes := fun i hi => absurd hi (Nat.not_lt_zero i)
      same := fun _ => ⟨ptr.trans entry.slice.1, cap.trans entry.slice.2.2⟩
      fresh := fun lt => absurd lt (lt_irrefl _)
      grown := by
        have quiet : H.Grown 0 s.mem t.mem := .plain fun x mine =>
          Changes.framed framed (List.mem_singleton_self (c.sp, 225)) x fun r mem => by
            obtain rfl := List.mem_singleton.mp mem
            exact off_frame (owned.records x mine)
        exact ⟨quiet.live, quiet.room.trans (by simp)⟩
      kept := fun x _ off => by
        rw [mem]
        have first : Changes [(c.sp, 192), (c.sp + 200, 25)] s.mem
            (storeLE 8 s.mem (c.sp + 0) (s.regs 1)) :=
          .store (by simp) (by decide : 0 + 8 ≤ 192) rfl _ _
        have second : Changes [(c.sp, 192), (c.sp + 200, 25)] _
            (storeLE 8 (storeLE 8 s.mem (c.sp + 0) (s.regs 1)) (c.sp + 200) (s.regs 10)) :=
          .store (by simp) (by decide : 0 + 8 ≤ 25) (BitVec.add_zero _).symm _ _
        exact (first.trans second) x (spared_prologue off) }
  exact Served.block (entry.head frame owned empty parses) fun t head =>
    head.returned moves alloc frame owned

end BtcLean.Impl.ISA.RV64.Separators
