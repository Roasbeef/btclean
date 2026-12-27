import BtcLean.Impl.ISA.X86.InterpreterReader

/-!
  # Publishing a payload in a new block

  When the old block is too small, GetScriptOp fills a new one before it
  touches the vector. The last part stores the three pointers, moves the
  iterator, writes the opcode and returns.

  Checked claims:
  * From the pointer stores the reader returns to its caller with the
    reference result and the payload in the new block.
  * It changes only the caller's three locals and its own frame.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs sp back ptr old cur new : Word} {mine rs : List (Word × Nat)}
  {k n i cap cap' : Nat} {g : Nat → Word} {u s : State} {post : State → Prop}
  {bytes prev tail : List UInt8} {op : UInt8}

/-- The writable places of one call. -/
def tokenArea (sp : Word) : Area :=
  ⟨sp + 18446744073709551520#64, sp + 184#64, sp + 180#64⟩

/-- The slots that must survive the storage calls: the saved registers with
the return link, the opcode with the iterator, and the vector. -/
def midSlots : List (Word × Nat) := [(18446744073709551544#64, 72), (180#64, 12), (288#64, 24)]

/-- The reader's frame while the new block is filled. The old vector has
been emptied and `cur` is the start of the payload. -/
structure Midway (sp fs old cur : Word) (cap : Nat) (u : State) (m : Memory) : Prop where
  /-- The saved registers and the guard. -/
  saves : ∀ off : Word, 24 ≤ off.toNat → off.toNat + 8 ≤ 88 →
    readLE m (sp + 18446744073709551520#64 + off) 8 =
      readLE (GetOp.saved fs u.regs u.mem) (sp + 18446744073709551520#64 + off) 8
  /-- The return link. -/
  link : readLE m (sp + 18446744073709551608#64) 8 =
    readLE u.mem (sp + 18446744073709551608#64) 8
  /-- The vector. -/
  header : Output.Header m (sp + 288#64) old old (old + word cap)
  /-- The iterator. -/
  cursor : readLE m (sp + 184#64) 8 = cur
  /-- The opcode is still marked invalid. -/
  opcode : readLE m (sp + 180#64) 4 = 0xff

/-- Slots inside a surviving slot are clear. -/
theorem mid_clear (gap : ∀ q ∈ rs, ∀ z ∈ spots sp midSlots, Apart q z) (o : Word) (j : Nat)
    (inside : ∃ z ∈ midSlots, (o - z.1).toNat + j ≤ z.2) : Clear rs (sp + o) j := by
  obtain ⟨z, own, fit⟩ := inside
  exact Clear.apart (r := (sp + o, j)) fun q mem =>
    (gap q mem _ (List.mem_map.mpr ⟨z, own, rfl⟩)).mono_right (Part.offsets fit)

/-- A saved word lies in the first surviving slot. -/
theorem save_part {off : Word} (lo : 24 ≤ off.toNat) (hi : off.toNat + 8 ≤ 88) :
    Part (sp + 18446744073709551520#64 + off, 8) (sp + 18446744073709551544#64, 72) := by
  rw [BitVec.add_assoc]
  refine Part.offsets ?_
  have : 18446744073709551520#64 + off - 18446744073709551544#64 = off - 24#64 := by
    rw [show (18446744073709551544#64 : Word) = 18446744073709551520#64 + 24#64 by decide,
      ← BitVec.sub_sub, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [this, BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using lo)]
  change off.toNat - 24 + 8 ≤ 72
  omega

/-- The frame survives steps that miss these slots. -/
theorem Midway.keeps (h : Midway sp fs old cur cap u m) (keep : H.Keeps rs m heap)
    (own : ∀ z ∈ spots sp midSlots, H.Owned m z.1 z.2)
    (gap : ∀ q ∈ rs, ∀ z ∈ spots sp midSlots, Apart q z) :
    Midway sp fs old cur cap u heap := by
  have same (o : Word) (j : Nat) (inside : ∃ z ∈ midSlots, (o - z.1).toNat + j ≤ z.2) :
      readLE heap (sp + o) j = readLE m (sp + o) j := by
    refine keep.read ?_ (mid_clear gap o j inside)
    obtain ⟨z, mem, fit⟩ := inside
    exact fun i lt => (own _ (List.mem_map.mpr ⟨z, mem, rfl⟩)).hit
      (Part.offsets (sp := sp) fit _ (hits_offset lt))
  refine ⟨fun off lo hi => ?_, (same _ 8 (by decide)).trans h.link, ⟨?_, ?_, ?_⟩,
    (same _ 8 (by decide)).trans h.cursor, (same _ 4 (by decide)).trans h.opcode⟩
  · rw [← h.saves off lo hi]
    have part := save_part (sp := sp) lo hi
    have first : (sp + 18446744073709551544#64, 72) ∈ spots sp midSlots := by simp [spots, midSlots]
    exact keep.read (fun i lt => (own _ first).hit (part _ (hits_offset lt)))
      (Clear.apart (r := (_, 8)) fun q mem => (gap q mem _ first).mono_right part)
  · exact (same _ 8 (by decide)).trans h.header.1
  · have := h.header.2.1
    rw [show sp + 288#64 + 8 = sp + 296#64 by rw [BitVec.add_assoc]; rfl] at this ⊢
    exact (same _ 8 (by decide)).trans this
  · have := h.header.2.2
    rw [show sp + 288#64 + 16 = sp + 304#64 by rw [BitVec.add_assoc]; rfl] at this ⊢
    exact (same _ 8 (by decide)).trans this

/-- The layout that the reader's code expects, at any later point. -/
theorem TokenCall.layout (h : TokenCall p H fs sp g m back ptr old cap prev bytes u)
    (ses : Session p H lib S base fs) (frame : StackFrame S 65760 1856 sp)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) k)
    (work2 : HeapWork H S base heap rs i)
    (data : ShaReply.argument heap ptr (word bytes.length) = bytes) :
    (tokenArea sp).Layout coreAMD64GetOpBase coreAMD64GetOp heap ptr (u.regs 6) bytes := by
  obtain ⟨area, -, entry, -⟩ := reader_entry (it := 184#64) (op := 180#64)
    (by decide) (ses.code work) h.call (frame.room ses (by decide)) ses.tls (frame.guard ses)
    h.iter h.opcode h.stop h.cursor h.gap h.read (lt_of_le_of_lt h.small (by decide)) h.data
  obtain ⟨⟨sep, code, -, script, range⟩, -⟩ := entry.layout (saved := u.mem) (by decide)
    fun _ _ _ => rfl
  rw [area] at sep code script
  exact ⟨sep, code, (ses.code work2 .read).1, script, range.span, range.bound,
    fun i lt => slice_byte data lt⟩

/-- The places that change after the copy. -/
def publishSlots : List (Word × Nat) :=
  [(18446744073709551520#64, 24), (184#64, 8), (180#64, 4), (288#64, 24)]

/-- The epilogue of the reader. -/
theorem leaveToken {v : State} (ses : Session p H lib S base fs)
    (h : TokenCall p H fs sp g m back ptr old cap prev bytes u) (user : back.toNat < 2 ^ 47)
    (read : UserSpan p.readable (sp + 18446744073709551520#64) 96)
    (code : Btcd.RiscV.Text.Mapped coreAMD64GetOpBase coreAMD64GetOp v.mem ∧
      UserSpan p.executable coreAMD64GetOpBase coreAMD64GetOp.size)
    (area : GetOp.area u.regs = tokenArea sp) (df : v.directionFlag = false)
    (pc : v.pc = coreAMD64GetOpBase + 322) (held : GetOp.HeldAt (sp + 288#64) (tokenArea sp) v.regs)
    (tls : v.fsBase = fs) (canary : readLE v.mem (fs + 40#64) 8 = readLE u.mem (fs + 40#64) 8)
    (link : readLE v.mem (u.regs 4) 8 = readLE u.mem (u.regs 4) 8)
    (saves : ∀ off : Word, 24 ≤ off.toNat → off.toNat + 8 ≤ 88 →
      readLE v.mem (sp + 18446744073709551520#64 + off) 8 =
        readLE (GetOp.saved fs u.regs u.mem) (sp + 18446744073709551520#64 + off) 8) :
    ∃ t, CheckedTrace p v t ∧ CallSite sp fs g back t ∧ t.mem = v.mem ∧ t.regs 0 = v.regs 0 := by
  have back1 := h.call.link
  have call := h.call
  obtain ⟨pcU, r, f, mU, fsU⟩ := u
  obtain ⟨pcV, rV, fV, mV, fsV⟩ := v
  obtain ⟨-, -, -, top1, kept⟩ := call
  dsimp only at *
  subst pc tls
  obtain ⟨b, last, path, -, step, pc3, tls3, ⟨r4, r3, r5, r12, r13, r14, r15⟩, mem3, rax⟩ :=
    GetOp.leaveWithAccess (mode := some p) (base := coreAMD64GetOpBase) (r := r) (m := mU)
      (vec := sp + 288#64) rV fV code.1 (by rw [area]; exact held) canary link
      (by rw [area]; exact fun {off} lo hi => saves off lo hi)
      (Need.some.mpr code.2) (Need.some.mpr ses.tls)
      (Need.some.mpr (by rw [area]; exact read)) (Need.some.mpr (by rw [back1]; exact user))
  have path : CheckedTrace p _ last := path.tail step
  refine ⟨last, path, ⟨pc3.trans back1, ?_, ?_, tls3, path.direction.trans df⟩, mem3, rax⟩
  · rw [r4, top1, BitVec.sub_add_cancel]
  · rw [calleeSaved_all] at kept ⊢
    exact ⟨r3.trans kept.1, r5.trans kept.2.1, r12.trans kept.2.2.1, r13.trans kept.2.2.2.1,
      r14.trans kept.2.2.2.2.1, r15.trans kept.2.2.2.2.2⟩

/-- From the pointer stores the reader returns with the new block. -/
theorem publishToken (ses : Session p H lib S base fs) (frame : StackFrame S 65760 1856 sp)
    (h : TokenCall p H fs sp g m back ptr old cap prev (op :: tail) u) (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) k)
    (work2 : HeapWork H S base s.mem rs i)
    (data : ShaReply.argument s.mem ptr (word (op :: tail).length) = op :: tail)
    (push : Payload op tail cap' n) (fit : n ≤ (tail.drop cap').length)
    (mid : Midway sp fs old (ptr + word (1 + cap')) cap u s.mem)
    (ready : GetOp.Prepared coreAMD64GetOpBase (sp + 288#64) new fs (tokenArea sp) s.mem op n s)
    (nonnull : new ≠ 0) (own : (new, n) ∈ rs) (df : s.directionFlag = false)
    (copied : ShaReply.argument s.mem new (word n) = Output.payload (op :: tail))
    (next : ∀ v, CallSite sp fs g back v → Changes (spots sp publishSlots) s.mem v.mem →
      TokenRead sp ptr new n (op :: tail) v → Served p lib post v) :
    Served p lib post s := by
  have room := frame.room ses (by decide)
  have link := h.call.link
  obtain ⟨area, top, entry, guard, caller, access⟩ := reader_entry (it := 184#64) (op := 180#64)
    (by decide) (ses.code work) h.call room ses.tls (frame.guard ses) h.iter h.opcode h.stop
    h.cursor h.gap h.read (lt_of_le_of_lt h.small (by decide)) h.data
  have area' : GetOp.area u.regs = tokenArea sp := area
  have layout := h.layout ses frame work work2 data
  have space := h.space ses frame work area
  rw [h.vector] at space
  have parse := access.parse
  rw [area'] at parse space
  have ex := access.text
  have away := space.header.away (by decide)
  obtain ⟨-, t, path1, pc1, mem1, held1, tls1, op1, len1, src1⟩ :=
    GetOp.installWithAccess (mode := some p) (Need.some.mpr ex)
      (Need.some.mpr ⟨parse.iter, room.store 288#64 24 (by decide)⟩) s ready layout.2.2.1
      space.headerCode away.2.1.flip mid.cursor
  have keep1 : Changes (spots sp publishSlots) s.mem t.mem := by
    rw [mem1]
    exact Changes.framed (Output.install_frame s.mem (sp + 288#64) new n)
      (by simp [spots, publishSlots])
  have fitSlots : ∀ o ∈ publishSlots, (o.1 + BitVec.ofNat 64 65760).toNat + o.2 ≤ 65760 + 1856 := by
    decide
  have work3 := frame.changes work2 keep1 fitSlots
  have ownGap (o : Word × Nat) (mem : o ∈ publishSlots) : DisjointRead (sp + o.1) o.2 new n :=
    ((work2.away _ own).mono_right (frame.slot o.1 o.2 (fitSlots o mem))).symm.reads
  have scriptGap : Clear (spots sp publishSlots) ptr (op :: tail).length := by
    intro r mem
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    have := h.gap.storeField (o.1 + 65760#64).toNat o.2 (fitSlots o own)
    rwa [show sp - BitVec.ofNat 64 65760 + BitVec.ofNat 64 (o.1 + 65760#64).toNat = sp + o.1 by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm o.1, ← BitVec.add_assoc,
        BitVec.sub_add_cancel]] at this
  have short : (word (op :: tail).length).toNat = (op :: tail).length :=
    Counts.value (lt_of_le_of_lt h.small (by decide))
  have layout3 := h.layout ses frame work work3
    ((keep1.argument (short.symm ▸ scriptGap)).trans data)
  obtain ⟨pcT, regsT, flagsT, memT, fsT⟩ := t
  dsimp only at pc1 mem1 held1 tls1 op1 len1 src1 keep1 work3 layout3
  subst pc1 tls1
  have fields : (tokenArea sp).Fields memT memT (ptr + word (1 + cap')) 0xff := by
    refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
    · rw [mem1]
      exact (Output.install_frame _ _ _ _ _ _ away.2.1.flip).trans mid.cursor
    · rw [mem1]
      exact (Output.install_frame _ _ _ _ _ _ away.2.2.flip).trans mid.opcode
  obtain ⟨-, v, path2, pc2, held2, tls2, keep2, result⟩ :=
    GetOp.writeResultWithAccess (mode := some p) (fs := fsT) (Need.some.mpr ex)
      (Need.some.mpr parse) regsT flagsT layout3 held1 fields op1 len1 src1 push fit
  have keep2' : Changes (spots sp publishSlots) memT v.mem := changes_of_reads fun x gap =>
    keep2 x 1 ⟨gap (sp + 18446744073709551520#64, 24) (by simp [spots, publishSlots]),
      gap (sp + 184#64, 8) (by simp [spots, publishSlots]),
      gap (sp + 180#64, 4) (by simp [spots, publishSlots])⟩
  have keep3 := keep1.trans keep2'
  have work4 := frame.changes work2 keep3 fitSlots
  have canary : readLE v.mem (fsT + 40#64) 8 = readLE u.mem (fsT + 40#64) 8 :=
    (ses.canary work4).trans (ses.canary work).symm
  have caller4 : readLE v.mem (u.regs 4) 8 = readLE u.mem (u.regs 4) 8 := by
    rw [top]
    exact (keep3.read (StackBlock.clearSpot sp 18446744073709551608#64 8 (by decide))).trans
      mid.link
  have far : ∀ q ∈ spots sp publishSlots, Apart q (sp + 18446744073709551544#64, 72) := by
    intro q mem
    have clear := StackBlock.clearSpot (os := publishSlots) sp 18446744073709551544#64 72
      (by decide +kernel) q mem
    exact Apart.of_reads (r := (sp + 18446744073709551544#64, 72)) clear
  obtain ⟨last, path3, site, mem3, rax⟩ := leaveToken ses h user
    (room.load 18446744073709551520#64 96 (by decide)) (ses.code work4 .read) area'
    (path2.direction.trans (path1.direction.trans df)) pc2 held2 tls2 canary caller4
    fun off lo hi => (keep3.read (Clear.apart (r := (_, 8)) fun q mem =>
      (far q mem).mono_right (save_part lo hi))).trans (mid.saves off lo hi)
  have count := (Output.span layout3.2.2.2.2 push fit).2.2.2
  refine .code (path1.trans (path2.trans path3)) (next last site (mem3 ▸ keep3)
    ⟨by rw [mem3, rax]; exact result, ?_⟩)
  · rw [mem3]
    have hdr : Output.Header memT (sp + 288#64) new (new + word n) (new + word n) := by
      rw [mem1]
      exact Output.install_header _ _ _ _
    have hdr := hdr.kept away keep2
    have pos := (work2.usable _ own).2
    have limit : n ≤ 4000000 := by
      have := (Output.span layout3.2.2.2.2 push fit).2.2.1
      have := h.small
      omega
    refine ⟨hdr.1, by rw [count]; exact hdr.2.1, hdr.2.2, count.le, by omega,
      ⟨fun eq => by simp only at pos; omega, fun eq => absurd eq nonnull⟩, ?_⟩
    rw [count]
    refine (keep3.argument ?_).trans copied
    rw [Counts.value (by omega)]
    intro r mem
    obtain ⟨o, own', rfl⟩ := List.mem_map.mp mem
    exact ownGap o own'

end BtcLean.Impl.ISA.X86.Interpreter
