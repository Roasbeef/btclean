import BtcLean.Impl.ISA.Core.StackVector
import BtcLean.Impl.ISA.RV64.CoreEvalTokenCall
import BtcLean.Impl.ISA.RV64.GetOpVector

/-!
  # Reading one opcode with its payload on RV64

  EvalScript reads each token into three locals. These are the iterator,
  the opcode and a byte vector for the payload. The vector keeps its block
  from token to token and grows only when a payload does not fit.

  Checked claims:
  * If the payload fits, the call returns the reference token result and
    the vector holds the payload in its old block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State put readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open CoreSha (saved)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell sp back ptr old : Word} {mine : List (Word × Nat)}
  {k n cap : Nat} {g : Nat → Word} {u : State} {post : State → Prop}
  {bytes prev : List UInt8}

/-- Equal one-byte reads outside the ranges bound the changes. -/
theorem changes_of_reads {rs : List (Word × Nat)}
    (same : ∀ x, Clear rs x 1 → readLE heap x 1 = readLE m x 1) : Changes rs m heap := by
  intro x gap
  have eq := same x fun r mem i lt => by
    obtain rfl : i = 0 := by omega
    simpa using gap r mem
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- A slice with these bytes. -/
theorem slice_of_bytes {a : Word} {data : List UInt8} (small : data.length < 2 ^ 64)
    (each : ∀ i, ∀ lt : i < data.length, m (a + word i) = data[i].toBitVec) :
    ShaReply.argument m a (word data.length) = data := by
  refine List.ext_getElem (slice_length m a small) fun i lt lt' => ?_
  simp [ShaReply.argument, each i lt']

/-- The slots that the reader may change. -/
def tokenSlots : List (Word × Nat) :=
  [(18446744073709547408#64, 4208), (208#64, 8), (204#64, 4), (312#64, 24)]

/-- The token and its payload are in the caller's locals. -/
structure TokenRead (sp ptr new : Word) (cap : Nat) (bytes : List UInt8) (v : State) : Prop where
  /-- The result, the iterator and the opcode. -/
  result : ReadResult bytes ptr (readLE v.mem (sp + 208#64) 8) (readLE v.mem (sp + 204#64) 4)
    (v.regs 10)
  /-- The payload. -/
  payload : ByteVector v.mem (sp + 312#64) new cap (Output.payload bytes)

/-- The writable places of one call. -/
def tokenArea (sp : Word) : Area :=
  ⟨sp + 18446744073709551504#64, sp + 208#64, sp + 204#64⟩

/-- The registers that the reader restores at the end. It keeps the address
of the stack guard in S2. -/
def tokenRegs (u : State) : Nat → Word :=
  put u.regs 18 (GetOp.guardAddress coreRV64GetOpBase u.mem)

/-- What the proofs of the reader's parts need at its entry. -/
structure ReaderEntry (p : Permissions) (sp ptr cell : Word) (bytes : List UInt8) (u : State) :
    Prop where
  /-- The writable places. -/
  area : GetOp.area u.regs = tokenArea sp
  /-- The arguments and the script. -/
  entry : (GetOp.area u.regs).Entry 112 coreRV64GetOpBase coreRV64GetOp u.mem ptr (u.regs 11) bytes
  /-- The pointer to the guard is not in the reader's frame. -/
  got : DisjointRead (GetOp.area u.regs).sp 112 (coreRV64GetOpBase + 0x6b153e) 8
  /-- The address of the guard. -/
  cell : GetOp.guardAddress coreRV64GetOpBase u.mem = cell
  /-- The reader does not write to the guard. -/
  guard : (GetOp.area u.regs).Clear 112 (GetOp.guardAddress coreRV64GetOpBase u.mem) 8
  /-- All accesses are allowed. -/
  access : GetOp.ReaderAccess p coreRV64GetOpBase u.regs u.mem ptr bytes.length

/-- An offset in the frame seen from its lower end. -/
theorem low_offset (sp o : Word) :
    sp - BitVec.ofNat 64 65776 + BitVec.ofNat 64 (o + 65776#64).toNat = sp + o := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm o, ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

/-- The conditions of the call give the entry conditions of the reader. -/
theorem TokenCall.entry (h : TokenCall p H sp g m back ptr old cap prev bytes u)
    (ses : Session p H lib S base cell) (frame : StackFrame S 65776 1744 sp)
    (work : HeapWork H S base u.mem mine k) : ReaderEntry p sp ptr cell bytes u := by
  have room := frame.room ses
  have seen := frame.seen ses work
  have code := ses.code work
  have ex := (code .read).2
  have image := (code .read).1
  simp only [Code.base, Code.image] at ex image
  have small := h.small
  have top := h.call.top
  have above {o : Word} {n : Nat} {a : Word} {k : Nat}
      (away : DisjointRead (sp - BitVec.ofNat 64 65776) (65776 + 1744) a n)
      (fit : (o + 65776#64).toNat + k ≤ 67520) : DisjointRead (sp + o) k a n := by
    have := away.storeField (o + 65776#64).toNat k fit
    rwa [low_offset] at this
  have area : GetOp.area u.regs = tokenArea sp := by
    rw [GetOp.area, top, h.iter, h.opcode]
    rfl
  have clear {a : Word} {n : Nat}
      (away : DisjointRead (sp - BitVec.ofNat 64 65776) (65776 + 1744) a n) :
      (GetOp.area u.regs).Clear 112 a n := by
    rw [area]
    exact ⟨above away (by decide), above away (by decide), above away (by decide)⟩
  have guardAt : GetOp.guardAddress coreRV64GetOpBase u.mem = cell := by
    rw [GetOp.guardAddress, show coreRV64GetOpBase + 0x6b153e = guardSlot from readGuard]
    exact seen.slot
  have span : (ptr + word bytes.length).toNat = ptr.toNat + bytes.length := by
    rw [BitVec.toNat_add, X86.Counts.value (by omega), Nat.mod_eq_of_lt (ses.ends h.read)]
  refine ⟨area, ⟨?_, ?_, ?_, clear fun i lt => ?_, image, clear h.gap,
    ⟨?_, by omega, fun i lt => ?_⟩, ?_⟩, ?_, guardAt, ?_, ⟨ex, ?_, ?_, ?_, ?_, ?_, h.read, ?_, ?_,
      ?_⟩⟩
  · rw [area]
    exact DisjointRead.atOffsets sp (by decide)
  · rw [area]
    exact DisjointRead.atOffsets sp (by decide)
  · rw [area]
    exact DisjointRead.atOffsets sp (by decide)
  · exact writeApart room.write ex.2 i lt
  · rw [h.stop, span]
  · exact slice_byte h.data lt
  · rw [area]
    exact h.cursor
  · rw [area, show coreRV64GetOpBase + 0x6b153e = guardSlot from readGuard]
    exact above seen.slotGap (by decide)
  · rw [guardAt]
    exact clear seen.gap
  · rw [readGuard]
    exact seen.slotRead
  · rw [guardAt]
    exact seen.read
  · rw [area]
    exact room.span _ _ (by decide)
  · rw [area]
    exact room.own _ _ (by decide)
  · rw [area]
    exact room.even _ 8 (by decide)
  · rw [h.iter]
    exact room.load _ _ (by decide) (by decide)
  · rw [h.iter]
    exact room.store _ _ (by decide) (by decide)
  · rw [h.opcode]
    exact room.store _ _ (by decide) (by decide)

/-- The registers that the caller expects back. -/
theorem TokenCall.site {v : State} (h : TokenCall p H sp g m back ptr old cap prev bytes u)
    (pc : v.pc = u.regs 1) (regs : GetOp.Restored u.regs v.regs) : CallSite sp g back v := by
  refine ⟨pc.trans h.call.link, regs.2.1.trans h.call.top, ?_⟩
  have kept := h.call.kept
  rw [saved_all] at kept ⊢
  obtain ⟨-, -, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := regs
  simp [*]

/-- The vector and its block are separate from everything else that the
reader uses. -/
theorem TokenCall.space (h : TokenCall p H sp g m back ptr old cap prev bytes u)
    (ses : Session p H lib S base cell) (frame : StackFrame S 65776 1744 sp)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) k)
    (area : GetOp.area u.regs = tokenArea sp) :
    Output.Space (GetOp.area u.regs) 112 (u.regs 13) old cap coreRV64GetOpBase coreRV64GetOp
      ptr bytes := by
  have room := frame.room ses
  have code := ses.code work
  have ex := (code .read).2
  simp only [Code.base, Code.image] at ex
  have slotGap (o : Word) (j : Nat) (fit : (o + 65776#64).toNat + j ≤ 67520) :
      DisjointRead (sp + o) j ptr bytes.length := by
    have := h.gap.storeField (o + 65776#64).toNat j fit
    rwa [low_offset] at this
  have blocks (b : Word × Nat) (own : Apart (old, cap) b ∨ cap = 0) :
      DisjointRead old cap b.1 b.2 ∧ DisjointRead b.1 b.2 old cap := by
    rcases own with own | rfl
    · exact ⟨own.reads, own.symm.reads⟩
    · exact ⟨fun _ _ => Nat.zero_le _, fun _ lt => absurd lt (by simp)⟩
  have mem (some : cap ≠ 0) : (old, cap) ∈ scriptBlocks old cap ++ mine := by
    rw [blocks_some some]
    exact List.mem_cons_self
  have slotBlock (o : Word) (j : Nat) (fit : (o + 65776#64).toNat + j ≤ 67520) :
      Apart (old, cap) (sp + o, j) ∨ cap = 0 := by
    by_cases none : cap = 0
    · exact .inr none
    · exact .inl ((work.away _ (mem none)).mono_right (frame.slot o j fit))
  rw [area, h.vector, tokenArea]
  refine ⟨by decide, ?_, ?_, ⟨DisjointRead.atOffsets sp (by decide),
    DisjointRead.atOffsets sp (by decide), DisjointRead.atOffsets sp (by decide)⟩,
    ⟨(blocks (sp + 18446744073709551504#64, 112) (slotBlock _ _ (by decide))).2,
      (blocks (sp + 208#64, 8) (slotBlock _ _ (by decide))).2,
      (blocks (sp + 204#64, 4) (slotBlock _ _ (by decide))).2⟩,
    (blocks (sp + 312#64, 24) (slotBlock _ _ (by decide))).1,
    writeApart (room.own 312#64 24 (by decide)) ex.2, slotGap 312#64 24 (by decide), ?_, ?_⟩
  · have low := room.write.1
    intro zero
    have : sp - BitVec.ofNat 64 65776 + word 66088 = 0 := by
      rw [← zero, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have := congrArg BitVec.toNat this
    rw [BitVec.toNat_add, show (word 66088).toNat = 66088 by decide] at this
    change _ = 0 at this
    omega
  · have := h.payload.small
    omega
  · by_cases none : cap = 0
    · subst none
      exact fun _ _ => Nat.zero_le _
    have small := h.payload.small
    exact writeApart (ses.writable work (r := (old, cap))
      ⟨_, List.mem_cons_of_mem _ (mem none), .refl⟩) ex.2
  · by_cases none : cap = 0
    · subst none
      exact fun _ _ => Nat.zero_le _
    exact (h.apart (old, cap) (by rw [blocks_some none]; exact List.mem_singleton_self _)).reads

/-- A payload that fits is copied into the old block. -/
theorem readFits (ses : Session p H lib S base cell) (frame : StackFrame S 65776 1744 sp)
    (h : TokenCall p H sp g m back ptr old cap prev bytes u)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) k)
    (fits : (Output.payload bytes).length ≤ cap)
    (next : ∀ v, CallSite sp g back v →
      Changes (spots sp tokenSlots ++ scriptBlocks old cap) u.mem v.mem →
      TokenRead sp ptr old cap bytes v → Served p lib post v) :
    Served p lib post u := by
  have room := frame.room ses
  obtain ⟨area, entry, got, guardAt, guard, access⟩ := h.entry ses frame work
  have space := h.space ses frame work area
  have header : Output.Header u.mem (u.regs 13) old (old + word prev.length) (old + word cap) := by
    rw [h.vector]
    exact ⟨h.payload.first, h.payload.last, h.payload.stop⟩
  have small := h.payload.small
  have mem (some : cap ≠ 0) : (old, cap) ∈ scriptBlocks old cap ++ mine := by
    rw [blocks_some some]
    exact List.mem_cons_self
  have blockGap : DisjointRead old cap cell 8 := by
    by_cases none : cap = 0
    · subst none
      exact fun _ _ => Nat.zero_le _
    exact (work.foreign (r := (cell, 8)) ses.guard (mem none)).reads
  have target : Span p.writable old (Output.payload bytes).length := by
    by_cases none : cap = 0
    · have : (Output.payload bytes).length = 0 := by omega
      rw [this]
      exact ⟨old.isLt.le, fun _ lt => absurd lt (by simp)⟩
    · exact ses.writable work (r := (old, _)) ⟨_, List.mem_cons_of_mem _ (mem none), .head fits⟩
  have vecGap : DisjointRead (sp + 312#64) 24 cell 8 :=
    (ses.away.mono (frame.slot 312#64 24 (by decide))).reads
  obtain ⟨b, v, path, -, last, pc, regs, same, holds, result⟩ :=
    GetOp.checked_withRoom entry space header fits got
      ⟨guard, by rw [guardAt, h.vector]; exact vecGap, by rw [guardAt]; exact blockGap⟩ access
      (by
        rw [h.vector]
        exact ⟨room.span _ _ (by decide), room.own _ _ (by decide), room.even _ 8 (by decide)⟩)
      target (by rw [h.call.link]; exact even_link h.even)
  have start : (⟨coreRV64GetOpBase, u.regs, u.mem⟩ : State) = u := by rw [← h.call.pc]
  rw [start] at path
  rw [h.iter, h.opcode] at result
  rw [h.vector] at holds same
  refine .code (path.tail last) (next v (h.site pc regs) ?_
    ⟨result, ⟨holds.1.1, holds.1.2.1, holds.1.2.2, fits, small, h.payload.null, ?_⟩⟩)
  · refine changes_of_reads fun x gap => same x 1 ?_
    have spot (o : Word × Nat) (own : o ∈ tokenSlots) : DisjointRead (sp + o.1) o.2 x 1 :=
      gap _ (List.mem_append_left _ (List.mem_map.mpr ⟨o, own, rfl⟩))
    rw [area]
    refine ⟨⟨?_, spot (208#64, 8) (by simp [tokenSlots]), spot (204#64, 4) (by simp [tokenSlots])⟩,
      spot (312#64, 24) (by simp [tokenSlots]), ?_⟩
    · have := (spot (18446744073709547408#64, 4208) (by simp [tokenSlots])).storeField 4096 112
        (by decide)
      rwa [BitVec.add_assoc] at this
    · by_cases none : cap = 0
      · subst none
        exact fun _ _ => Nat.zero_le _
      exact gap (old, cap) (List.mem_append_right _ (by
        rw [blocks_some none]; exact List.mem_singleton_self _))
  · exact slice_of_bytes (by omega) holds.2

end BtcLean.Impl.ISA.RV64.CoreEval
