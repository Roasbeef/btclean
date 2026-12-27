import BtcLean.Impl.ISA.RV64.CoreEvalReader
import BtcLean.Impl.ISA.RV64.GetOpInstall

/-!
  # Publishing a payload in a new block on RV64

  When the old block is too small, GetScriptOp fills a new one before it
  touches the vector. The last part stores the three pointers, moves the
  iterator, writes the opcode and returns.

  Checked claims:
  * From the pointer stores the reader returns to its caller with the
    reference result and the payload in the new block.
  * It changes only the caller's three locals and its own frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {cell sp back ptr old cur new : Word} {mine rs : List (Word × Nat)}
  {k n i cap cap' : Nat} {g : Nat → Word} {u s : State} {post : State → Prop}
  {bytes prev tail : List UInt8} {op : UInt8}

/-- The slots that must survive the storage calls: the saved registers,
the opcode with the iterator, and the vector. -/
def midSlots : List (Word × Nat) := [(18446744073709551528#64, 88), (204#64, 12), (312#64, 24)]

/-- The reader's frame while the new block is filled. The old vector has
been emptied and `cur` is the start of the payload. -/
structure Midway (sp old cur : Word) (cap : Nat) (u : State) (m : Memory) : Prop where
  /-- The saved registers and the guard. -/
  saves : ∀ off : Word, 24 ≤ off.toNat → off.toNat + 8 ≤ 112 →
    readLE m (sp + 18446744073709551504#64 + off) 8 =
      readLE (GetOp.saved coreRV64GetOpBase u.regs u.mem) (sp + 18446744073709551504#64 + off) 8
  /-- The vector. -/
  header : Output.Header m (sp + 312#64) old old (old + word cap)
  /-- The iterator. -/
  cursor : readLE m (sp + 208#64) 8 = cur
  /-- The opcode is still marked invalid. -/
  opcode : readLE m (sp + 204#64) 4 = 0xff

/-- Slots inside a surviving slot are clear. -/
theorem mid_clear (gap : ∀ q ∈ rs, ∀ z ∈ spots sp midSlots, Apart q z) (o : Word) (j : Nat)
    (inside : ∃ z ∈ midSlots, (o - z.1).toNat + j ≤ z.2) : Clear rs (sp + o) j := by
  obtain ⟨z, own, fit⟩ := inside
  exact Clear.apart (r := (sp + o, j)) fun q mem =>
    (gap q mem _ (List.mem_map.mpr ⟨z, own, rfl⟩)).mono_right (Part.offsets fit)

/-- A saved word lies in the first surviving slot. -/
theorem save_part {off : Word} (lo : 24 ≤ off.toNat) (hi : off.toNat + 8 ≤ 112) :
    Part (sp + 18446744073709551504#64 + off, 8) (sp + 18446744073709551528#64, 88) := by
  rw [BitVec.add_assoc]
  refine Part.offsets ?_
  have : 18446744073709551504#64 + off - 18446744073709551528#64 = off - 24#64 := by
    rw [show (18446744073709551528#64 : Word) = 18446744073709551504#64 + 24#64 by decide,
      ← BitVec.sub_sub, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [this, BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using lo)]
  change off.toNat - 24 + 8 ≤ 88
  omega

/-- The frame survives steps that miss these slots. -/
theorem Midway.keeps (h : Midway sp old cur cap u m) (keep : H.Keeps rs m heap)
    (own : ∀ z ∈ spots sp midSlots, H.Owned m z.1 z.2)
    (gap : ∀ q ∈ rs, ∀ z ∈ spots sp midSlots, Apart q z) :
    Midway sp old cur cap u heap := by
  have same (o : Word) (j : Nat) (inside : ∃ z ∈ midSlots, (o - z.1).toNat + j ≤ z.2) :
      readLE heap (sp + o) j = readLE m (sp + o) j := by
    refine keep.read ?_ (mid_clear gap o j inside)
    obtain ⟨z, mem, fit⟩ := inside
    exact fun i lt => (own _ (List.mem_map.mpr ⟨z, mem, rfl⟩)).hit
      (Part.offsets (sp := sp) fit _ (hits_offset lt))
  refine ⟨fun off lo hi => ?_, ⟨?_, ?_, ?_⟩,
    (same _ 8 (by decide)).trans h.cursor, (same _ 4 (by decide)).trans h.opcode⟩
  · rw [← h.saves off lo hi]
    have part := save_part (sp := sp) lo hi
    have first : (sp + 18446744073709551528#64, 88) ∈ spots sp midSlots := by simp [spots, midSlots]
    exact keep.read (fun i lt => (own _ first).hit (part _ (hits_offset lt)))
      (Clear.apart (r := (_, 8)) fun q mem => (gap q mem _ first).mono_right part)
  · exact (same _ 8 (by decide)).trans h.header.1
  · have := h.header.2.1
    rw [show sp + 312#64 + 8 = sp + 320#64 by rw [BitVec.add_assoc]; rfl] at this ⊢
    exact (same _ 8 (by decide)).trans this
  · have := h.header.2.2
    rw [show sp + 312#64 + 16 = sp + 328#64 by rw [BitVec.add_assoc]; rfl] at this ⊢
    exact (same _ 8 (by decide)).trans this

/-- The layout that the reader's code expects, at any later point. -/
theorem TokenCall.layout (h : TokenCall p H sp g m back ptr old cap prev bytes u)
    (ses : Session p H lib S base cell) (frame : StackFrame S 65776 1744 sp)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) k)
    (work2 : HeapWork H S base heap rs i)
    (data : ShaReply.argument heap ptr (word bytes.length) = bytes) :
    (tokenArea sp).Layout coreRV64GetOpBase coreRV64GetOp heap ptr (u.regs 11) bytes := by
  obtain ⟨area, entry, -⟩ := h.entry ses frame work
  obtain ⟨⟨sep, code, -, script, range⟩, -⟩ := entry.layout (saved := u.mem) (by decide)
    fun _ _ _ => rfl
  rw [area] at sep code script
  exact ⟨sep, code, (ses.code work2 .read).1, script, range.span, range.bound,
    fun i lt => slice_byte data lt⟩

/-- The places that change after the copy. -/
def publishSlots : List (Word × Nat) :=
  [(18446744073709551504#64, 24), (208#64, 8), (204#64, 4), (312#64, 24)]

/-- The epilogue of the reader. -/
theorem leaveToken {v : State} (ses : Session p H lib S base cell)
    (frame : StackFrame S 65776 1744 sp)
    (h : TokenCall p H sp g m back ptr old cap prev bytes u)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) k)
    (work2 : HeapWork H S base v.mem rs i) (pc : v.pc = coreRV64GetOpBase + 222)
    (held : GetOp.HeldAt (sp + 312#64) (tokenArea sp) (tokenRegs u) v.regs)
    (saves : ∀ off : Word, 24 ≤ off.toNat → off.toNat + 8 ≤ 112 →
      readLE v.mem (sp + 18446744073709551504#64 + off) 8 =
        readLE (GetOp.saved coreRV64GetOpBase u.regs u.mem)
          (sp + 18446744073709551504#64 + off) 8) :
    ∃ t, CheckedTrace p v t ∧ CallSite sp g back t ∧ t.mem = v.mem ∧ t.regs 10 = v.regs 10 := by
  obtain ⟨area, -, -, guardAt, -, access⟩ := h.entry ses frame work
  have code := ses.code work2 .read
  obtain ⟨pcV, rV, mV⟩ := v
  dsimp only at *
  subst pc
  obtain ⟨b, last, path, -, step, pc3, regs, mem3, result⟩ :=
    GetOp.leaveWithAccess (mode := some p) (base := coreRV64GetOpBase) (r := u.regs) (m := u.mem)
      (vec := sp + 312#64) rV code.1 (by rw [area]; exact held)
      (by rw [guardAt]; exact (ses.canary work2).trans (ses.canary work).symm)
      (by rw [h.call.link]; exact even_link h.even)
      (by rw [area]; exact fun {off} lo hi => saves off lo hi)
      (Need.some.mpr code.2) (Need.some.mpr access.guard)
      (Need.some.mpr ⟨access.read, access.aligned⟩)
  exact ⟨last, path.tail step, h.site pc3 regs, mem3, result⟩

/-- From the pointer stores the reader returns with the new block. -/
theorem publishToken (ses : Session p H lib S base cell) (frame : StackFrame S 65776 1744 sp)
    (h : TokenCall p H sp g m back ptr old cap prev (op :: tail) u)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) k)
    (work2 : HeapWork H S base s.mem rs i)
    (data : ShaReply.argument s.mem ptr (word (op :: tail).length) = op :: tail)
    (push : Payload op tail cap' n) (fit : n ≤ (tail.drop cap').length)
    (mid : Midway sp old (ptr + word (1 + cap')) cap u s.mem)
    (ready : GetOp.Prepared coreRV64GetOpBase (sp + 312#64) new (tokenArea sp)
      (tokenRegs u) s.mem op n s)
    (nonnull : new ≠ 0) (own : (new, n) ∈ rs)
    (copied : ShaReply.argument s.mem new (word n) = Output.payload (op :: tail))
    (next : ∀ v, CallSite sp g back v → Changes (spots sp publishSlots) s.mem v.mem →
      TokenRead sp ptr new n (op :: tail) v → Served p lib post v) :
    Served p lib post s := by
  have room := frame.room ses
  obtain ⟨area, -, -, -, -, access⟩ := h.entry ses frame work
  have layout := h.layout ses frame work work2 data
  have space := h.space ses frame work area
  rw [h.vector] at space
  have parse := access.parse
  rw [area] at parse space
  have ex := access.text
  have away := space.header.away (by decide)
  obtain ⟨t, path1, pc1, mem1, held1, op1, len1, src1⟩ :=
    GetOp.installWithAccess (mode := some p) s ready (Need.some.mpr ex)
      (Need.some.mpr ⟨parse.iter, room.own 312#64 24 (by decide), room.even _ 8 (by decide)⟩)
      layout.2.2.1 space.headerCode mid.cursor
  have keep1 : Changes (spots sp publishSlots) s.mem t.mem := by
    rw [mem1]
    exact Changes.framed (Output.install_frame s.mem (sp + 312#64) new n)
      (by simp [spots, publishSlots])
  have fitSlots : ∀ o ∈ publishSlots, (o.1 + BitVec.ofNat 64 65776).toNat + o.2 ≤ 65776 + 1744 := by
    decide
  have work3 := frame.changes work2 keep1 fitSlots
  have ownGap (o : Word × Nat) (mem : o ∈ publishSlots) : DisjointRead (sp + o.1) o.2 new n :=
    ((work2.away _ own).mono_right (frame.slot o.1 o.2 (fitSlots o mem))).symm.reads
  have scriptGap : Clear (spots sp publishSlots) ptr (op :: tail).length := by
    intro r mem
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    have := h.gap.storeField (o.1 + 65776#64).toNat o.2 (fitSlots o own)
    rwa [low_offset] at this
  have short : (word (op :: tail).length).toNat = (op :: tail).length :=
    X86.Counts.value (lt_of_le_of_lt h.small (by decide))
  have layout3 := h.layout ses frame work work3
    ((keep1.argument (short.symm ▸ scriptGap)).trans data)
  obtain ⟨pcT, regsT, memT⟩ := t
  dsimp only at pc1 mem1 held1 op1 len1 src1 keep1 work3 layout3
  subst pc1
  have fields : (tokenArea sp).Fields memT memT (ptr + word (1 + cap')) 0xff := by
    refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
    · rw [mem1]
      exact (Output.install_frame _ _ _ _ _ _ away.2.1.flip).trans mid.cursor
    · rw [mem1]
      exact (Output.install_frame _ _ _ _ _ _ away.2.2.flip).trans mid.opcode
  obtain ⟨v, path2, pc2, held2, keep2, result⟩ :=
    GetOp.writeResultWithAccess (mode := some p) (Need.some.mpr ex)
      (Need.some.mpr parse) regsT layout3 held1 fields op1 len1 src1 push fit
  have keep2' : Changes (spots sp publishSlots) memT v.mem := changes_of_reads fun x gap =>
    keep2 x 1 ⟨gap (sp + 18446744073709551504#64, 24) (by simp [spots, publishSlots]),
      gap (sp + 208#64, 8) (by simp [spots, publishSlots]),
      gap (sp + 204#64, 4) (by simp [spots, publishSlots])⟩
  have keep3 := keep1.trans keep2'
  have work4 := frame.changes work2 keep3 fitSlots
  have far : ∀ q ∈ spots sp publishSlots, Apart q (sp + 18446744073709551528#64, 88) := by
    intro q mem
    have clear := StackBlock.clearSpot (os := publishSlots) sp 18446744073709551528#64 88
      (by decide +kernel) q mem
    exact Apart.of_reads (r := (sp + 18446744073709551528#64, 88)) clear
  obtain ⟨last, path3, site, mem3, rax⟩ := leaveToken ses frame h work work4 pc2 held2
    fun off lo hi => (keep3.read (Clear.apart (r := (_, 8)) fun q mem =>
      (far q mem).mono_right (save_part lo hi))).trans (mid.saves off lo hi)
  have count := (Output.span layout3.2.2.2.2 push fit).2.2.2
  refine .code (path1.trans (path2.trans path3)) (next last site (mem3 ▸ keep3)
    ⟨by rw [mem3, rax]; exact result, ?_⟩)
  · rw [mem3]
    have hdr : Output.Header memT (sp + 312#64) new (new + word n) (new + word n) := by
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
    rw [X86.Counts.value (by omega)]
    intro r mem
    obtain ⟨o, own', rfl⟩ := List.mem_map.mp mem
    exact ownGap o own'

end BtcLean.Impl.ISA.RV64.CoreEval
