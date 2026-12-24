import BtcLean.Impl.ISA.RangeOffsets
import BtcLean.Impl.ISA.X86.GetOpFresh
import BtcLean.Impl.ISA.X86.InterpreterReaderPublish

/-!
  # Filling a larger block with a payload

  When a payload does not fit, GetScriptOp requests a block of the exact
  size and copies the payload into it. The old block stays until then.

  Checked claims:
  * The new block holds the payload when the reader tests the old pointer.
  * Only the reader's frame and the caller's three locals have changed.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs sp back ptr old cur new : Word} {mine rs : List (Word × Nat)}
  {k n i cap cap' : Nat} {g : Nat → Word} {u s : State} {post : State → Prop}
  {bytes prev tail : List UInt8} {op : UInt8}

/-- The reader's own stack pointer. -/
abbrev inner (sp : Word) : Word := sp + 18446744073709551520#64

/-- The reader has parsed a push that does not fit. The vector is empty
and nothing has been requested yet. -/
structure TooLarge (sp fs old ptr : Word) (cap : Nat) (u : State) (op : UInt8)
    (tail : List UInt8) (cap' n : Nat) (s : State) : Prop where
  /-- The registers at the request. -/
  selected : GetOp.Selected coreAMD64GetOpBase (sp + 288#64) (ptr + word (1 + cap')) old fs
    (tokenArea sp) s.mem op n cap s
  /-- The payload in the script. -/
  push : Payload op tail cap' n
  /-- It is complete. -/
  fit : n ≤ (tail.drop cap').length
  /-- It does not fit in the old block. -/
  large : cap < n
  /-- The frame. -/
  mid : Midway sp fs old (ptr + word (1 + cap')) cap u s.mem
  /-- Only the reader's frame and the three locals have changed. -/
  keep : Changes (spots sp tokenSlots) u.mem s.mem
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false

/-- The parser finds the payload and compares it with the capacity. -/
theorem parseLarge (ses : Session p H lib S base fs) (frame : StackFrame S 65760 1856 sp)
    (h : TokenCall p H fs sp g m back ptr old cap prev bytes u)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) k)
    (large : cap < (Output.payload bytes).length) :
    ∃ s op tail cap' n, CheckedTrace p u s ∧ bytes = op :: tail ∧
      n = (Output.payload bytes).length ∧ TooLarge sp fs old ptr cap u op tail cap' n s := by
  have room := frame.room ses (by decide)
  obtain ⟨area, top, entry, guard, caller, access⟩ := reader_entry (it := 184#64) (op := 180#64)
    (by decide) (ses.code work) h.call room ses.tls (frame.guard ses) h.iter h.opcode h.stop
    h.cursor h.gap h.read (lt_of_le_of_lt h.small (by decide)) h.data
  have area' : GetOp.area u.regs = tokenArea sp := area
  have space := h.space ses frame work area
  have header : Output.Header u.mem (u.regs 1) old (old + word prev.length) (old + word cap) := by
    rw [h.vector]
    exact ⟨h.payload.first, h.payload.last, h.payload.stop⟩
  have pc0 := h.call.pc
  have tls0 := h.call.tls
  have df := h.direction
  have vector := h.vector
  obtain ⟨pcU, r, f, mU, fsU⟩ := u
  dsimp only at *
  subst pc0 tls0
  obtain ⟨-, ⟨pc1, r1, f1, m1, fs1⟩, path1, pcE, memE, tlsE, heldE, lastE, argE⟩ :=
    GetOp.checkedEnter (f := f) entry guard access.tls access.write access.text
  dsimp only at pcE memE tlsE heldE lastE argE
  subst pcE memE tlsE
  have saved := GetOp.savedFrame fs1 r mU
  obtain ⟨layout, cursor⟩ := entry.layout space.room saved
  have ready := space.savedHeader saved header
  have away := space.header.away space.room
  obtain ⟨-, s2, path2, parsed⟩ :=
    GetOp.parseVectorWithAccess (mode := some p) (fs := fs1) (Need.some.mpr access.text)
      (Need.some.mpr access.parse) (Need.some.mpr (by
        rw [vector]
        exact ⟨room.load 288#64 24 (by decide), by
          simpa [BitVec.add_assoc] using room.store 296#64 8 (by decide)⟩))
      r1 f1 layout heldE cursor lastE argE space.nonnull away space.headerCode space.headerScript
  rcases parsed with done | copy
  · have none := Output.noData done.1.2.2.2.2 (done.2.resolve_left space.nonnull)
    simp [none] at large
  obtain ⟨pc2, r2, f2, m2, fs2⟩ := s2
  obtain ⟨-, atLoad, held, fsEq, op, tail, cap', n, rfl, -, push, fit, fields, code, src, len,
    count⟩ := copy
  dsimp only at atLoad held fsEq fields code src len count
  subst atLoad fsEq
  have changes : Output.Frame (GetOp.area r) (GetOp.saved fs2 r mU) m2 (r 1) old cap :=
    Output.afterParse fields.1
  have only : Output.Frame (GetOp.area r) (GetOp.saved fs2 r mU) m2 (r 1) old 0 :=
    Output.afterParse fields.1
  have prior := space.layout layout changes
  obtain ⟨bound, -, total, dataLen⟩ := Output.span prior.2.2.2.2 push fit
  rw [dataLen] at large
  have hdr := (ready.reset away.2.2).kept away fields.1
  obtain ⟨-, s3, path3, selected⟩ :=
    GetOp.capacityWithAccess (mode := some p) (fs := fs2) (Need.some.mpr access.text)
      (Need.some.mpr ⟨vector ▸ room.load 288#64 24 (by decide), access.parse.iter⟩)
      f2 prior.2.2.1 held fields.2.1 hdr space.small bound code src len count
  have mem3 := selected.1
  have path : CheckedTrace p _ s3 := path1.trans (path2.trans path3)
  have all : Output.Preserved (GetOp.area r) 88 (r 1) old 0 mU m2 := fun a j out =>
    (only _ _ (out.1.away (by decide)) out.2.1 out.2.2).trans (saved a j out.1.1)
  have none (a : Word) (j : Nat) : DisjointRead old 0 a j := fun _ _ => Nat.zero_le _
  refine ⟨s3, op, tail, cap', n, path, rfl, dataLen.symm, ?_, push, fit, large, ?_, ?_,
    path.direction.trans df⟩
  · rw [mem3, ← vector, ← area']
    exact selected
  · rw [mem3]
    refine ⟨fun off lo hi => ?_, ?_, vector ▸ hdr, ?_, ?_⟩
    · have := space.slot entry changes lo hi
      rwa [area] at this
    · rw [← top]
      exact all _ _ ⟨caller, by rw [vector, top]; exact DisjointRead.atOffsets sp (by decide),
        none _ _⟩
    · have := fields.2.1
      rwa [area] at this
    · have := fields.2.2
      rwa [area] at this
  · rw [mem3]
    refine changes_of_reads fun x gap => all x 1 ?_
    have spot (o : Word × Nat) (own : o ∈ tokenSlots) : DisjointRead (sp + o.1) o.2 x 1 :=
      gap _ (List.mem_map.mpr ⟨o, own, rfl⟩)
    rw [area, vector]
    refine ⟨⟨?_, spot (184#64, 8) (by simp [tokenSlots]), spot (180#64, 4) (by simp [tokenSlots])⟩,
      spot (288#64, 24) (by simp [tokenSlots]), none _ _⟩
    have := (spot (18446744073709547416#64, 4200) (by simp [tokenSlots])).storeField 4104 88
      (by decide)
    rwa [BitVec.add_assoc] at this

/-- Everything that one token call may change. -/
def tokenRanges (sp old : Word) (cap : Nat) : List (Word × Nat) :=
  spots sp tokenSlots ++ scriptBlocks old cap

/-- The spills around one storage call. -/
def spillSlots : List (Word × Nat) := [(18446744073709551512#64, 24)]

/-- The two spills and the return link of a storage call. -/
theorem spills_changes {a b link : Word} :
    Changes (spots sp spillSlots) m
      (storeLE 8 (storeLE 8 (storeLE 8 m (inner sp + 8) a) (inner sp) b) (inner sp - 8) link) := by
  have one : inner sp + 8 = sp + 18446744073709551528#64 := by rw [BitVec.add_assoc]; rfl
  have two : inner sp - 8 = sp + 18446744073709551512#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  rw [one, two]
  exact StackReads.spot (StackReads.spot (StackReads.spot .refl _ (by decide)) _ (by decide)) _
    (by decide)

/-- The new block holds the payload and the old one is still there. -/
structure Filled (H : Heap (Data p)) (S : Word × Nat) (base : Memory) (sp fs old ptr new : Word)
    (cap : Nat) (mine : List (Word × Nat)) (k : Nat) (u : State) (op : UInt8) (tail : List UInt8)
    (cap' n : Nat) (v : State) : Prop where
  /-- The registers at the test of the old pointer. -/
  copied : ∃ m, GetOp.Copied coreAMD64GetOpBase (sp + 288#64) (ptr + word (1 + cap')) new fs
    (tokenArea sp) m op n v
  /-- The storage. -/
  work : HeapWork H S base v.mem ((new, n) :: (scriptBlocks old cap ++ mine)) k
  /-- The bound on the changes. -/
  trail : HeapTrail H (tokenRanges sp old cap) u.mem v.mem [(new, n)]
  /-- The frame. -/
  mid : Midway sp fs old (ptr + word (1 + cap')) cap u v.mem
  /-- The contents. -/
  data : ShaReply.argument v.mem new (word n) = Output.payload (op :: tail)
  /-- The block is not null. -/
  nonnull : new ≠ 0
  /-- The direction flag is clear. -/
  direction : v.directionFlag = false

/-- The reader's own frame. -/
theorem innerFrame (frame : StackFrame S 65760 1856 sp) : StackFrame S 65664 96 (inner sp) :=
  frame.callee (by rw [BitVec.add_assoc]; exact (BitVec.add_zero sp).symm) (by decide) (by decide)
    (by decide)

/-- The script lies outside everything that the call may change. -/
theorem TokenCall.clear (h : TokenCall p H fs sp g m back ptr old cap prev bytes u) :
    ∀ r ∈ tokenRanges sp old cap, Apart r (ptr, bytes.length) := by
  intro r mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    have fit : ∀ o ∈ tokenSlots, (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by decide
    have := h.gap.storeField (o.1 + 65760#64).toNat o.2 (fit o own)
    rw [show sp - BitVec.ofNat 64 65760 + BitVec.ofNat 64 (o.1 + 65760#64).toNat = sp + o.1 by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm o.1, ← BitVec.add_assoc,
        BitVec.sub_add_cancel]] at this
    exact .of_reads (r := (ptr, bytes.length)) this
  · exact h.apart r mem

/-- The script keeps its bytes during the call. -/
theorem TokenCall.script (h : TokenCall p H fs sp g m back ptr old cap prev bytes u)
    (keep : H.Keeps (tokenRanges sp old cap) u.mem heap) :
    ShaReply.argument heap ptr (word bytes.length) = bytes := by
  have value : (word bytes.length).toNat = bytes.length :=
    Counts.value (lt_of_le_of_lt h.small (by decide))
  exact (keep.argument (value.symm ▸ h.owned)
    (value.symm ▸ Clear.apart (r := (ptr, _)) h.clear)).trans h.data

/-- A complete push takes its payload from the script. -/
theorem payload_eq (push : Payload op tail cap' n) (fit : n ≤ (tail.drop cap').length) :
    Output.payload (op :: tail) = (tail.drop cap').take n := by
  rw [Output.payload, Scan.read, push.2.2.2, ite_eq_left fit]

/-- After the request the reader copies the payload. -/
theorem copyPayload {v : State} (ses : Session p H lib S base fs)
    (frame : StackFrame S 65760 1856 sp)
    (h : TokenCall p H fs sp g m back ptr old cap prev (op :: tail) u)
    (push : Payload op tail cap' n) (fit : n ≤ (tail.drop cap').length) (large : cap < n)
    (bound : n ≤ 10000)
    (work : HeapWork H S base v.mem ((v.regs 0, n) :: (scriptBlocks old cap ++ mine)) k)
    (trail : HeapTrail H (tokenRanges sp old cap) u.mem v.mem [(v.regs 0, n)])
    (mid : Midway sp fs old (ptr + word (1 + cap')) cap u v.mem)
    (pc : v.pc = coreAMD64GetOpBase + 409) (tls : v.fsBase = fs) (df : v.directionFlag = false)
    (held : GetOp.HeldAt (sp + 288#64) (tokenArea sp) v.regs)
    (length : readLE v.mem (inner sp) 8 = word n)
    (limit : readLE v.mem (inner sp + 8) 8 = ptr + word (1 + cap') + word n)
    (opcode : v.regs 14 = word op.toNat) (source : v.regs 13 = ptr + word (1 + cap'))
    (size : v.regs 15 = word n) (nonnull : v.regs 0 ≠ 0) :
    ∃ t new, CheckedTrace p v t ∧
      Filled H S base sp fs old ptr new cap mine k u op tail cap' n t := by
  have room := frame.room ses (by decide)
  have srcFit : 1 + cap' + n ≤ (op :: tail).length := by
    have := push.2.1
    rw [List.length_drop] at fit
    simp only [List.length_cons]
    omega
  have shortAll := h.small
  have own : (v.regs 0, n) ∈ (v.regs 0, n) :: (scriptBlocks old cap ++ mine) :=
    List.mem_cons_self
  have script := h.script trail.keeps
  have code := ses.code work .read
  have write := ses.writable work (r := (v.regs 0, n)) ⟨_, List.mem_cons_of_mem _ own, .refl⟩
    (by dsimp only; omega)
  have gap : DisjointRead (v.regs 0) n (ptr + word (1 + cap')) n := by
    refine (Apart.mono_right (r := (v.regs 0, n)) (fun x hit other => ?_)
      (Part.at_ (s := (ptr, (op :: tail).length)) (word (1 + cap')) n (by
        rw [Counts.value (by omega)]; exact srcFit))).reads
    obtain ⟨j, lt, eq⟩ := Hits.offset other
    obtain ⟨r, mem, hit'⟩ := trail.fresh _ List.mem_cons_self x hit (eq ▸ h.owned j lt)
    exact h.clear r mem x hit' other
  have stack := room.load 18446744073709551520#64 16 (by decide)
  obtain ⟨pcV, r, f, mV, fsV⟩ := v
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, copied⟩ := GetOp.afterAllocWithAccess (mode := some p) (fs := fsV)
    (base := coreAMD64GetOpBase) (w := tokenArea sp) (vec := sp + 288#64) (op := op) (n := n)
    (src := ptr + word (1 + cap')) (fresh := r 0)
    (Need.some.mpr code.2) (Need.some.mpr stack)
    (Need.some.mpr ⟨h.read.field (1 + cap') n srcFit, write⟩) f code.1 (write.apart code.2) gap
    (by omega) (by omega) held length limit opcode source size rfl
  obtain ⟨-, held2, -, -, -, -, -, frame2, bytes2⟩ := id copied
  have keep : Changes [(r 0, n)] mV t.mem := Changes.framed frame2 (List.mem_singleton_self _)
  have inside : ∀ q ∈ [(r 0, n)], ∃ z ∈ S :: (r 0, n) :: (scriptBlocks old cap ++ mine),
      Part q z := fun q mem => ⟨q, by simp [List.mem_singleton.mp mem], .refl⟩
  have owned : ∀ q ∈ [(r 0, n)], H.Owned mV q.1 q.2 := fun q mem => work.owned (inside q mem)
  have slotOwned : ∀ z ∈ spots sp midSlots, H.Owned mV z.1 z.2 := frame.owned work (by decide)
  refine ⟨t, r 0, path, ⟨mV, copied⟩, work.changes keep inside, trail.changes keep owned
    fun q mem => ⟨q, List.mem_append_right _ mem, .refl⟩, mid.keeps (.changes keep owned) slotOwned
    fun q mem z mem' => ?_, ?_, nonnull, path.direction.trans df⟩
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

/-- A new block receives the payload. -/
theorem fillBlock (ses : Session p H lib S base fs) (frame : StackFrame S 65760 1856 sp)
    (h : TokenCall p H fs sp g m back ptr old cap prev (op :: tail) u)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) (k + 1))
    (at_ : TooLarge sp fs old ptr cap u op tail cap' n s)
    (next : ∀ v new, Filled H S base sp fs old ptr new cap mine k u op tail cap' n v →
      Served p lib post v) : Served p lib post s := by
  have room := frame.room ses (by decide)
  obtain ⟨selected, push, fit, large, mid, keep, df⟩ := at_
  have slots : ∀ o ∈ tokenSlots, (o.1 + BitVec.ofNat 64 65760).toNat + o.2 ≤ 65760 + 1856 := by
    decide
  have mids : ∀ o ∈ midSlots, (o.1 + BitVec.ofNat 64 65760).toNat + o.2 ≤ 65760 + 1856 := by
    decide
  have work1 := frame.changes work keep slots
  have trail1 : HeapTrail H (tokenRanges sp old cap) u.mem s.mem [] :=
    HeapTrail.start.changes keep (frame.owned work slots) fun q mem =>
      ⟨q, List.mem_append_left _ (List.mem_append_left _ mem), .refl⟩
  have code := ses.code work1 .read
  obtain ⟨pc, r, f, mS, seg⟩ := s
  obtain ⟨-, held, fsEq, opcode, size, branch⟩ := selected
  dsimp only at *
  subst fsEq
  rw [ite_eq_left large] at branch
  obtain ⟨atNew, srcEq, endEq, length, count⟩ := branch
  subst atNew
  have r4 : r 4 = inner sp := held.1
  have below : inner sp - 8 = sp + 18446744073709551512#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have bound : n ≤ 10000 := by
    have := h.small
    rw [List.length_drop] at fit
    simp only [List.length_cons] at this
    omega
  obtain ⟨-, t, path1, pc1, top1, arg1, tls1, mem1, kept1⟩ :=
    GetOp.allocWithAccess (mode := some p) (fs := seg) (n := n) (r := r)
      (Need.some.mpr code.2) (Need.some.mpr (by decide))
      (Need.some.mpr (by
        rw [r4, below]
        exact ⟨room.store 18446744073709551520#64 16 (by decide),
          room.store 18446744073709551512#64 8 (by decide)⟩)) f code.1
      (r4 ▸ (room.store 18446744073709551520#64 16 (by decide)).apart code.2) count length
      (by omega)
  rw [r4] at top1 mem1
  have keep1 : Changes (spots sp spillSlots) mS t.mem := mem1 ▸ spills_changes
  have spill : ∀ o ∈ spillSlots, (o.1 + BitVec.ofNat 64 65760).toNat + o.2 ≤ 65760 + 1856 := by
    decide
  have work2 := frame.changes work1 keep1 spill
  have trail2 := trail1.changes keep1 (frame.owned work1 spill) (by
    intro q mem
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    obtain rfl := List.mem_singleton.mp own
    exact ⟨(sp + 18446744073709547416#64, 4200), by simp [tokenRanges, spots, tokenSlots],
      Part.offsets (by decide)⟩)
  have mid2 := mid.keeps (.changes keep1 (frame.owned work1 spill)) (frame.owned work1 mids)
    (spots_apart (by decide))
  have call : Calling (inner sp) seg t.regs _ (HeapService.new).base (coreAMD64GetOpBase + 409) t :=
    ⟨pc1.trans (by decide), tls1, mem1, top1, fun _ _ => rfl⟩
  have df1 := path1.direction.trans df
  refine .code path1 (createBlock ses (innerFrame frame) (by decide) (by decide) call df1
    (by decide) work2 trail2 ⟨(sp + 18446744073709547416#64, 4200), by
      simp [tokenRanges, spots, tokenSlots], ?_⟩ arg1 (by omega) (by unfold heapLimit; omega)
    fun v site some keep3 work3 trail3 => ?_)
  · rw [callRange, inner, BitVec.add_assoc]
    exact Part.offsets (by decide)
  have scratch : ∀ q ∈ [callRange (inner sp)], ∀ z ∈ spots sp midSlots, Apart q z := by
    rw [callRange, inner, BitVec.add_assoc]
    exact spots_apart (os := [(_, 4096)]) (by decide)
  have mid3 := mid2.keeps keep3 (frame.owned work2 mids) scratch
  have owned : (v.regs 0, n) ∈ (v.regs 0, n) :: (scriptBlocks old cap ++ mine) :=
    List.mem_cons_self
  have link3 {o : Word} (own : H.Owned t.mem (sp + o) 8)
      (far : SlotsApart (18446744073709547416#64, 4096) (o, 8)) :
      readLE v.mem (sp + o) 8 = readLE t.mem (sp + o) 8 := by
    refine keep3.read own (Clear.apart (r := (sp + o, 8)) fun q mem => ?_)
    obtain rfl := List.mem_singleton.mp mem
    rw [callRange, inner, BitVec.add_assoc]
    exact far.spots
  have eight : inner sp + 8 = sp + 18446744073709551528#64 := by rw [BitVec.add_assoc]; rfl
  rw [eight, below] at mem1
  have saved := site.kept
  rw [calleeSaved_all] at saved
  obtain ⟨s3, s5, s12, s13, s14, s15⟩ := saved
  obtain ⟨w, new, path3, filled⟩ := copyPayload ses frame h push fit large bound work3 trail3 mid3
    site.pc site.tls site.direction
    ⟨site.top, by rw [s5, kept1 5 (by decide) (by decide)]; exact held.2.1,
      by rw [s12, kept1 12 (by decide) (by decide)]; exact held.2.2.1,
      by rw [s3, kept1 3 (by decide) (by decide)]; exact held.2.2.2⟩
    (by
      rw [link3 (work2.owned ⟨S, List.mem_cons_self, frame.slot _ _ (by decide)⟩) (by decide), mem1,
        StackReads.skip _ _ (by decide), StackReads.eight, length])
    (by
      rw [eight, link3 (work2.owned ⟨S, List.mem_cons_self, frame.slot _ _ (by decide)⟩)
        (by decide), mem1, StackReads.skip _ _ (by decide), StackReads.skip _ _ (by decide),
        StackReads.eight, endEq])
    (by rw [s14, kept1 14 (by decide) (by decide), opcode])
    (by rw [s13, kept1 13 (by decide) (by decide), srcEq])
    (by rw [s15, kept1 15 (by decide) (by decide), size]) some
  exact .code path3 (next w new filled)

end BtcLean.Impl.ISA.X86.Interpreter
