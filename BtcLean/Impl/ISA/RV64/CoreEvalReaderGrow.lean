import BtcLean.Impl.ISA.RV64.CoreEvalTooLarge
import BtcLean.Impl.ISA.RV64.GetOpAlloc

/-!
  # Filling a larger block with a payload on RV64

  When a payload does not fit, GetScriptOp requests a block of the exact
  size and copies the payload into it. The old block stays until then.

  Checked claims:
  * The new block holds the payload when the reader tests the old pointer.
  * Only the reader's frame and the caller's three locals have changed.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State put readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {cell sp back ptr old cur new : Word} {mine rs : List (Word × Nat)}
  {k n i cap cap' : Nat} {g : Nat → Word} {u s : State} {post : State → Prop}
  {bytes prev tail : List UInt8} {op : UInt8}

/-- The parser finds the payload and compares it with the capacity. -/
theorem parseLarge (ses : Session p H lib S base cell) (frame : StackFrame S 65776 1744 sp)
    (h : TokenCall p H sp g m back ptr old cap prev bytes u)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) k)
    (large : cap < (Output.payload bytes).length) :
    ∃ s op tail cap' n, CheckedTrace p u s ∧ bytes = op :: tail ∧
      n = (Output.payload bytes).length ∧ TooLarge sp old ptr cap u op tail cap' n s := by
  have room := frame.room ses
  obtain ⟨area, entry, got, -, guard, access⟩ := h.entry ses frame work
  have space := h.space ses frame work area
  have header : Output.Header u.mem (u.regs 13) old (old + word prev.length) (old + word cap) := by
    rw [h.vector]
    exact ⟨h.payload.first, h.payload.last, h.payload.stop⟩
  have start : (⟨coreRV64GetOpBase, u.regs, u.mem⟩ : State) = u := by rw [← h.call.pc]
  have vector := h.vector
  obtain ⟨⟨pc1, r1, m1⟩, path1, pcE, memE, heldE, lastE, argE⟩ :=
    GetOp.checkedEnter entry got guard access.cell access.guard access.write access.aligned
      access.text
  rw [start] at path1
  dsimp only at pcE memE heldE lastE argE
  subst pcE memE
  have saved := GetOp.savedFrame coreRV64GetOpBase u.regs u.mem
  obtain ⟨layout, cursor⟩ := entry.layout space.room saved
  have ready := space.savedHeader saved header
  have away := space.header.away space.room
  have fields : Span p.readable (u.regs 13) 24 ∧ Span p.writable (u.regs 13) 24 ∧
      (u.regs 13).toNat % 8 = 0 := by
    rw [vector]
    exact ⟨room.span 312#64 24 (by decide), room.own 312#64 24 (by decide),
      room.even 312#64 8 (by decide)⟩
  obtain ⟨s2, path2, parsed⟩ :=
    GetOp.parseVectorWithAccess (mode := some p) (Need.some.mpr access.text)
      (Need.some.mpr access.parse) (Need.some.mpr fields)
      r1 layout heldE cursor lastE argE space.nonnull away space.headerCode space.headerScript
  rcases parsed with done | copy
  · have none := Output.noData done.1.2.2.2 (done.2.resolve_left space.nonnull)
    simp [none] at large
  obtain ⟨pc2, r2, m2⟩ := s2
  obtain ⟨-, atLoad, held, op, tail, cap', n, rfl, -, push, fit, places, code, src, len,
    count⟩ := copy
  dsimp only at atLoad held places code src len count
  subst atLoad
  have changes : Output.Frame (GetOp.area u.regs) (GetOp.saved coreRV64GetOpBase u.regs u.mem) m2
      (u.regs 13) old cap := Output.afterParse places.1
  have only : Output.Frame (GetOp.area u.regs) (GetOp.saved coreRV64GetOpBase u.regs u.mem) m2
      (u.regs 13) old 0 := Output.afterParse places.1
  have prior := space.layout layout changes
  obtain ⟨bound, -, total, dataLen⟩ := Output.span prior.2.2.2.2 push fit
  rw [dataLen] at large
  have hdr := (ready.reset away.2.2).kept away places.1
  obtain ⟨s3, path3, selected⟩ :=
    GetOp.capacityWithAccess (mode := some p) prior.2.2.1 (Need.some.mpr access.text)
      (Need.some.mpr ⟨fields.1, fields.2.2, access.parse.iter⟩)
      held places.2.1 hdr space.small bound code src len count
  have mem3 := selected.1
  have path : CheckedTrace p _ s3 := path1.trans (path2.trans path3)
  have all : Output.Preserved (GetOp.area u.regs) 112 (u.regs 13) old 0 u.mem m2 :=
    fun a j out =>
      (only _ _ (out.1.away (by decide)) out.2.1 out.2.2).trans (saved a j out.1.1)
  have none (a : Word) (j : Nat) : DisjointRead old 0 a j := fun _ _ => Nat.zero_le _
  refine ⟨s3, op, tail, cap', n, path, rfl, dataLen.symm, ?_, push, fit, large, ?_, ?_⟩
  · rw [mem3, ← vector, ← area]
    exact selected
  · rw [mem3]
    refine ⟨fun off lo hi => ?_, vector ▸ hdr, ?_, ?_⟩
    · have := space.slot entry changes lo hi
      rwa [area] at this
    · have := places.2.1
      rwa [area] at this
    · have := places.2.2
      rwa [area] at this
  · rw [mem3]
    refine changes_of_reads fun x gap => all x 1 ?_
    have spot (o : Word × Nat) (own : o ∈ tokenSlots) : DisjointRead (sp + o.1) o.2 x 1 :=
      gap _ (List.mem_map.mpr ⟨o, own, rfl⟩)
    rw [area, vector]
    refine ⟨⟨?_, spot (208#64, 8) (by simp [tokenSlots]), spot (204#64, 4) (by simp [tokenSlots])⟩,
      spot (312#64, 24) (by simp [tokenSlots]), none _ _⟩
    have := (spot (18446744073709547408#64, 4208) (by simp [tokenSlots])).storeField 4096 112
      (by decide)
    rwa [BitVec.add_assoc] at this

/-- Everything that one token call may change. -/
def tokenRanges (sp old : Word) (cap : Nat) : List (Word × Nat) :=
  spots sp tokenSlots ++ scriptBlocks old cap

/-- The spills around one storage call. -/
def spillSlots : List (Word × Nat) := [(18446744073709551504#64, 16)]

/-- The second spill. -/
theorem inner_eight : inner sp + 8 = sp + 18446744073709551512#64 := by
  rw [BitVec.add_assoc]
  rfl

/-- The two spills of a storage call. -/
theorem spills_changes {a b : Word} :
    Changes (spots sp spillSlots) m
      (storeLE 8 (storeLE 8 m (inner sp + 8) a) (inner sp) b) := by
  rw [inner_eight]
  exact X86.StackReads.spot (X86.StackReads.spot .refl _ (by decide)) _ (by decide)

/-- The new block holds the payload and the old one is still there. -/
structure Filled (H : Heap (Data p)) (S : Word × Nat) (base : Memory) (sp old ptr new : Word)
    (cap : Nat) (mine : List (Word × Nat)) (k : Nat) (u : State) (op : UInt8) (tail : List UInt8)
    (cap' n : Nat) (v : State) : Prop where
  /-- The registers at the test of the old pointer. -/
  copied : ∃ m, GetOp.Copied coreRV64GetOpBase (sp + 312#64) (ptr + word (1 + cap')) new
    (tokenArea sp) (tokenRegs u) m op n v
  /-- The storage. -/
  work : HeapWork H S base v.mem ((new, n) :: (scriptBlocks old cap ++ mine)) k
  /-- The bound on the changes. -/
  trail : HeapTrail H (tokenRanges sp old cap) u.mem v.mem [(new, n)]
  /-- The frame. -/
  mid : Midway sp old (ptr + word (1 + cap')) cap u v.mem
  /-- The contents. -/
  data : ShaReply.argument v.mem new (word n) = Output.payload (op :: tail)
  /-- The block is not null. -/
  nonnull : new ≠ 0

/-- The reader's own frame. -/
theorem innerFrame (frame : StackFrame S 65776 1744 sp) : StackFrame S 65664 112 (inner sp) :=
  frame.callee (by rw [BitVec.add_assoc]; exact (BitVec.add_zero sp).symm) (by decide) (by decide)
    (by decide)

/-- The script lies outside everything that the call may change. -/
theorem TokenCall.clear (h : TokenCall p H sp g m back ptr old cap prev bytes u) :
    ∀ r ∈ tokenRanges sp old cap, Apart r (ptr, bytes.length) := by
  intro r mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    have fit : ∀ o ∈ tokenSlots, (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by decide
    have := h.gap.storeField (o.1 + 65776#64).toNat o.2 (fit o own)
    rw [low_offset] at this
    exact .of_reads (r := (ptr, bytes.length)) this
  · exact h.apart r mem

/-- The script keeps its bytes during the call. -/
theorem TokenCall.script (h : TokenCall p H sp g m back ptr old cap prev bytes u)
    (keep : H.Keeps (tokenRanges sp old cap) u.mem heap) :
    ShaReply.argument heap ptr (word bytes.length) = bytes := by
  have value : (word bytes.length).toNat = bytes.length :=
    X86.Counts.value (lt_of_le_of_lt h.small (by decide))
  exact (keep.argument (value.symm ▸ h.owned)
    (value.symm ▸ Clear.apart (r := (ptr, _)) h.clear)).trans h.data

/-- A complete push takes its payload from the script. -/
theorem payload_eq (push : Payload op tail cap' n) (fit : n ≤ (tail.drop cap').length) :
    Output.payload (op :: tail) = (tail.drop cap').take n := by
  rw [Output.payload, Scan.read, push.2.2.2, ite_eq_left fit]

/-- After the request the reader copies the payload. -/
theorem copyPayload {v : State} (ses : Session p H lib S base cell)
    (frame : StackFrame S 65776 1744 sp)
    (h : TokenCall p H sp g m back ptr old cap prev (op :: tail) u)
    (push : Payload op tail cap' n) (fit : n ≤ (tail.drop cap').length) (large : cap < n)
    (bound : n ≤ 4000000)
    (work : HeapWork H S base v.mem ((v.regs 10, n) :: (scriptBlocks old cap ++ mine)) k)
    (trail : HeapTrail H (tokenRanges sp old cap) u.mem v.mem [(v.regs 10, n)])
    (mid : Midway sp old (ptr + word (1 + cap')) cap u v.mem)
    (pc : v.pc = coreRV64GetOpBase + 318)
    (held : GetOp.HeldAt (sp + 312#64) (tokenArea sp) (tokenRegs u)
      (put (put v.regs 12 (sp + 204#64)) 13 (sp + 312#64)))
    (dst : readLE v.mem (inner sp) 8 = sp + 204#64)
    (hdr : readLE v.mem (inner sp + 8) 8 = sp + 312#64)
    (opcode : v.regs 19 = word op.toNat) (source : v.regs 9 = ptr + word (1 + cap'))
    (limit : v.regs 23 = ptr + word (1 + cap') + word n) (size : v.regs 20 = word n)
    (length : v.regs 21 = word n) (nonnull : v.regs 10 ≠ 0) :
    ∃ t new, CheckedTrace p v t ∧
      Filled H S base sp old ptr new cap mine k u op tail cap' n t := by
  have room := frame.room ses
  have srcFit : 1 + cap' + n ≤ (op :: tail).length := by
    have := push.2.1
    rw [List.length_drop] at fit
    simp only [List.length_cons]
    omega
  have shortAll := h.small
  have own : (v.regs 10, n) ∈ (v.regs 10, n) :: (scriptBlocks old cap ++ mine) :=
    List.mem_cons_self
  have script := h.script trail.keeps
  have code := ses.code work .read
  have write := ses.writable work (r := (v.regs 10, n)) ⟨_, List.mem_cons_of_mem _ own, .refl⟩
  have gap : DisjointRead (v.regs 10) n (ptr + word (1 + cap')) n := by
    refine (Apart.mono_right (r := (v.regs 10, n)) (fun x hit other => ?_)
      (Part.at_ (s := (ptr, (op :: tail).length)) (word (1 + cap')) n (by
        rw [X86.Counts.value (by omega)]; exact srcFit))).reads
    obtain ⟨j, lt, eq⟩ := Hits.offset other
    obtain ⟨r, mem, hit'⟩ := trail.fresh _ List.mem_cons_self x hit (eq ▸ h.owned j lt)
    exact h.clear r mem x hit' other
  obtain ⟨pcV, r, mV⟩ := v
  dsimp only at *
  subst pc
  obtain ⟨t, path, copied⟩ := GetOp.afterAllocWithAccess (mode := some p)
    (base := coreRV64GetOpBase) (w := tokenArea sp) (vec := sp + 312#64) (op := op) (n := n)
    (src := ptr + word (1 + cap')) (fresh := r 10) code.1
    (Need.some.mpr code.2) (Need.some.mpr ⟨room.load _ 8 (by decide) (by decide), by
      rw [tokenArea, inner_eight]
      exact room.load _ 8 (by decide) (by decide)⟩)
    (Need.some.mpr ⟨h.read.field (1 + cap') n srcFit, write⟩) (writeApart write code.2.2) gap
    (by omega) (by omega) held dst hdr opcode source limit size length rfl
  obtain ⟨-, held2, -, -, -, -, frame2, bytes2⟩ := id copied
  have keep : Changes [(r 10, n)] mV t.mem := Changes.framed frame2 (List.mem_singleton_self _)
  have inside : ∀ q ∈ [(r 10, n)], ∃ z ∈ S :: (r 10, n) :: (scriptBlocks old cap ++ mine),
      Part q z := fun q mem => ⟨q, by simp [List.mem_singleton.mp mem], .refl⟩
  have owned : ∀ q ∈ [(r 10, n)], H.Owned mV q.1 q.2 := fun q mem => work.owned (inside q mem)
  have slotOwned : ∀ z ∈ spots sp midSlots, H.Owned mV z.1 z.2 := frame.owned work (by decide)
  refine ⟨t, r 10, path, ⟨mV, copied⟩, work.changes keep inside, trail.changes keep owned
    fun q mem => ⟨q, List.mem_append_right _ mem, .refl⟩, mid.keeps (.changes keep owned) slotOwned
    fun q mem z mem' => ?_, ?_, nonnull⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact (work.away _ own).mono_right (frame.slots (os := midSlots) (by decide) z mem')
  · have value : ((tail.drop cap').take n).length = n := by
      rw [List.length_take, Nat.min_eq_left fit]
    rw [payload_eq push fit]
    conv_lhs => rw [← value]
    refine slice_of_bytes (by omega) fun i lt => ?_
    rw [bytes2 i (by omega), BitVec.add_assoc, word, word, ← BitVec.ofNat_add,
      ← word, slice_byte script (by omega)]
    simp only [List.getElem_take, List.getElem_drop]
    congr 1
    rw [List.getElem_cons]
    simp only [show ¬1 + cap' + i = 0 by omega, ↓reduceDIte,
      show 1 + cap' + i - 1 = cap' + i by omega]

/-- The reader's registers after a storage call and the reload of its two
spills. -/
theorem held_back {r t : Nat → Word} {pc : Word} {initial : Nat → Word} {v : State}
    (held : GetOp.HeldAt (sp + 312#64) (tokenArea sp) initial r)
    (same : ∀ j ∈ CoreSha.saved, t j = r j) (site : CallSite (inner sp) t pc v) :
    GetOp.HeldAt (sp + 312#64) (tokenArea sp) initial
      (put (put v.regs 12 (sp + 204#64)) 13 (sp + 312#64)) := by
  have kept (j : Nat) (mem : j ∈ CoreSha.saved) : v.regs j = r j :=
    (site.kept j mem).trans (same j mem)
  obtain ⟨-, r8, -, -, r18, r3, r4, r24, r25, r26, r27⟩ := held
  exact ⟨site.top, (kept 8 (by decide)).trans r8, rfl, rfl, (kept 18 (by decide)).trans r18,
    (kept 3 (by decide)).trans r3, (kept 4 (by decide)).trans r4,
    (kept 24 (by decide)).trans r24, (kept 25 (by decide)).trans r25,
    (kept 26 (by decide)).trans r26, (kept 27 (by decide)).trans r27⟩

/-- The two spills can be read back. -/
theorem spills_read {a b : Word} {ms : Memory}
    (mem : heap = storeLE 8 (storeLE 8 ms (inner sp + 8) a) (inner sp) b) :
    readLE heap (sp + 18446744073709551504#64) 8 = b ∧
      readLE heap (sp + 18446744073709551512#64) 8 = a := by
  rw [inner_eight] at mem
  subst mem
  exact ⟨X86.StackReads.eight _ _ _,
    (X86.StackReads.skip _ _ (by decide)).trans (X86.StackReads.eight _ _ _)⟩

/-- A new block receives the payload. -/
theorem fillBlock (ses : Session p H lib S base cell) (frame : StackFrame S 65776 1744 sp)
    (h : TokenCall p H sp g m back ptr old cap prev (op :: tail) u)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) (k + units n))
    (at_ : TooLarge sp old ptr cap u op tail cap' n s)
    (next : ∀ v new, Filled H S base sp old ptr new cap mine k u op tail cap' n v →
      Served p lib post v) : Served p lib post s := by
  have room := frame.room ses
  obtain ⟨selected, push, fit, large, mid, keep⟩ := at_
  have slots : ∀ o ∈ tokenSlots, (o.1 + BitVec.ofNat 64 65776).toNat + o.2 ≤ 65776 + 1744 := by
    decide
  have mids : ∀ o ∈ midSlots, (o.1 + BitVec.ofNat 64 65776).toNat + o.2 ≤ 65776 + 1744 := by
    decide
  have work1 := frame.changes work keep slots
  have trail1 : HeapTrail H (tokenRanges sp old cap) u.mem s.mem [] :=
    HeapTrail.start.changes keep (frame.owned work slots) fun q mem =>
      ⟨q, List.mem_append_left _ (List.mem_append_left _ mem), .refl⟩
  have code := ses.code work1 .read
  obtain ⟨pc, r, mS⟩ := s
  obtain ⟨-, held, opcode, size, branch⟩ := selected
  dsimp only at *
  rw [ite_eq_left large] at branch
  obtain ⟨atNew, srcEq, endEq, length⟩ := branch
  subst atNew
  have top : r 2 = inner sp := held.1
  have bound : n ≤ 4000000 := by
    have := h.small
    rw [List.length_drop] at fit
    simp only [List.length_cons] at this
    omega
  obtain ⟨t, path1, pc1, link1, arg1, mem1, kept1⟩ :=
    GetOp.allocWithAccess (mode := some p) (n := n) (r := r) code.1
      (Need.some.mpr code.2) (Need.some.mpr (by
        rw [top, inner_eight]
        exact ⟨room.store _ 8 (by decide) (by decide), room.store _ 8 (by decide) (by decide)⟩))
      (by decide) (writeApart (top ▸ room.own _ 16 (by decide)) code.2.2) length (by omega)
  rw [top, held.2.2.1, held.2.2.2.1] at mem1
  have keep1 : Changes (spots sp spillSlots) mS t.mem := mem1 ▸ spills_changes
  have spill : ∀ o ∈ spillSlots, (o.1 + BitVec.ofNat 64 65776).toNat + o.2 ≤ 65776 + 1744 := by
    decide
  have work2 := frame.changes work1 keep1 spill
  have trail2 := trail1.changes keep1 (frame.owned work1 spill) (by
    intro q mem
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    obtain rfl := List.mem_singleton.mp own
    exact ⟨(sp + 18446744073709547408#64, 4208), by simp [tokenRanges, spots, tokenSlots],
      Part.offsets (by decide)⟩)
  have mid2 := mid.keeps (.changes keep1 (frame.owned work1 spill)) (frame.owned work1 mids)
    (spots_apart (by decide))
  have call : Calling (inner sp) t.regs t.mem (HeapService.new).base (coreRV64GetOpBase + 318) t :=
    ⟨pc1.trans (by decide), rfl, link1, (kept1 2 (by decide) (by decide)).trans top,
      fun _ _ => rfl⟩
  refine .code path1 (createBlockLarge ses (innerFrame frame) (by decide) call
    (by decide) work2 trail2 ⟨(sp + 18446744073709547408#64, 4208), by
      simp [tokenRanges, spots, tokenSlots], ?_⟩ arg1 (by omega) (by unfold largeLimit; omega)
    fun v site some keep3 work3 trail3 => ?_)
  · rw [callRange, inner, BitVec.add_assoc]
    exact Part.offsets (by decide)
  have scratch : ∀ q ∈ [callRange (inner sp)], ∀ z ∈ spots sp midSlots, Apart q z := by
    rw [callRange, inner, BitVec.add_assoc]
    exact spots_apart (os := [(_, 4096)]) (by decide)
  have mid3 := mid2.keeps keep3 (frame.owned work2 mids) scratch
  have link3 {o : Word} (fits : (o + BitVec.ofNat 64 65776).toNat + 8 ≤ 65776 + 1744)
      (far : SlotsApart (18446744073709547408#64, 4096) (o, 8)) :
      readLE v.mem (sp + o) 8 = readLE t.mem (sp + o) 8 := by
    refine keep3.read (work2.owned (r := (sp + o, 8)) ⟨S, List.mem_cons_self, frame.slot _ _ fits⟩)
      (Clear.apart (r := (sp + o, 8)) fun q mem => ?_)
    obtain rfl := List.mem_singleton.mp mem
    rw [callRange, inner, BitVec.add_assoc]
    exact far.spots
  have same (j : Nat) (mem : j ∈ CoreSha.saved) : v.regs j = r j :=
    (site.kept j mem).trans (kept1 j (by rintro rfl; simp [CoreSha.saved] at mem)
      (by rintro rfl; simp [CoreSha.saved] at mem))
  obtain ⟨w, new, path3, filled⟩ := copyPayload ses frame h push fit large bound work3 trail3 mid3
    site.pc
    (held_back held (fun j mem => kept1 j (by rintro rfl; simp [CoreSha.saved] at mem)
      (by rintro rfl; simp [CoreSha.saved] at mem)) site)
    ((link3 (by decide) (by decide)).trans (spills_read mem1).1)
    (by rw [inner_eight]; exact (link3 (by decide) (by decide)).trans (spills_read mem1).2)
    ((same 19 (by decide)).trans opcode) ((same 9 (by decide)).trans srcEq)
    ((same 23 (by decide)).trans endEq) ((same 20 (by decide)).trans size)
    ((same 21 (by decide)).trans length) some
  exact .code path3 (next w new filled)

end BtcLean.Impl.ISA.RV64.CoreEval
