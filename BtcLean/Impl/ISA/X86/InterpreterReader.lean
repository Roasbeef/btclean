import BtcLean.Impl.ISA.Core.StackVector
import BtcLean.Impl.ISA.X86.CheckSigReader
import BtcLean.Impl.ISA.X86.CheckSigVectorStorage
import BtcLean.Impl.ISA.X86.GetOpCheckedExpand
import BtcLean.Impl.ISA.X86.GetOpVector

/-!
  # Reading one opcode with its payload

  EvalScript reads each token into three locals. These are the iterator,
  the opcode and a byte vector for the payload. The vector keeps its block
  from token to token and grows only when a payload does not fit.

  Checked claims:
  * If the payload fits, the call returns the reference token result and
    the vector holds the payload in its old block.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs sp back ptr old : Word} {mine : List (Word × Nat)}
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

/-- What the reader needs from its caller's frame and from the script. -/
structure TokenCall (p : Permissions) (H : Heap (Data p)) (fs sp : Word) (g : Nat → Word)
    (m : Memory) (back ptr old : Word) (cap : Nat) (prev bytes : List UInt8) (u : State) :
    Prop where
  /-- The call. -/
  call : Calling sp fs g m coreAMD64GetOpBase back u
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The first argument is the iterator. -/
  iter : u.regs 7 = sp + 184#64
  /-- The second argument is the end of the script. -/
  stop : u.regs 6 = ptr + word bytes.length
  /-- The third argument is the opcode. -/
  opcode : u.regs 2 = sp + 180#64
  /-- The fourth argument is the payload vector. -/
  vector : u.regs 1 = sp + 288#64
  /-- The iterator points to the rest of the script. -/
  cursor : readLE u.mem (sp + 184#64) 8 = ptr
  /-- The vector holds the previous payload. -/
  payload : ByteVector u.mem (sp + 288#64) old cap prev
  /-- The script can be read. -/
  read : UserSpan p.readable ptr bytes.length
  /-- The script is short. -/
  small : bytes.length ≤ 10000
  /-- The script is not in the frame. -/
  gap : DisjointRead (sp - BitVec.ofNat 64 65760) (65760 + 1856) ptr bytes.length
  /-- Nor in the block of the vector. -/
  apart : ∀ b ∈ scriptBlocks old cap, Apart b (ptr, bytes.length)
  /-- The script bytes are in use. -/
  owned : H.Owned u.mem ptr bytes.length
  /-- The script bytes. -/
  data : ShaReply.argument u.mem ptr (word bytes.length) = bytes

/-- The slots that the reader may change. -/
def tokenSlots : List (Word × Nat) :=
  [(18446744073709547416#64, 4200), (184#64, 8), (180#64, 4), (288#64, 24)]

/-- The token and its payload are in the caller's locals. -/
structure TokenRead (sp ptr new : Word) (cap : Nat) (bytes : List UInt8) (v : State) : Prop where
  /-- The result, the iterator and the opcode. -/
  result : ReadResult bytes ptr (readLE v.mem (sp + 184#64) 8) (readLE v.mem (sp + 180#64) 4)
    (v.regs 0)
  /-- The payload. -/
  payload : ByteVector v.mem (sp + 288#64) new cap (Output.payload bytes)

/-- The vector and its block are separate from everything else that the
reader uses. -/
theorem TokenCall.space (h : TokenCall p H fs sp g m back ptr old cap prev bytes u)
    (ses : Session p H lib S base fs) (frame : StackFrame S 65760 1856 sp)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) k)
    (area : GetOp.area u.regs = ⟨sp + 18446744073709551520#64, sp + 184#64, sp + 180#64⟩) :
    Output.Space (GetOp.area u.regs) 88 (u.regs 1) old cap coreAMD64GetOpBase coreAMD64GetOp
      ptr bytes := by
  have room := frame.room ses (by decide)
  have code := ses.code work
  have ex := (code .read).2
  simp only [Code.base, Code.image] at ex
  have slotGap (o : Word) (j : Nat) (fit : (o + 65760#64).toNat + j ≤ 67616) :
      DisjointRead (sp + o) j ptr bytes.length := by
    have := h.gap.storeField (o + 65760#64).toNat j fit
    rwa [show sp - BitVec.ofNat 64 65760 + BitVec.ofNat 64 (o + 65760#64).toNat = sp + o by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm o, ← BitVec.add_assoc,
        BitVec.sub_add_cancel]] at this
  have blocks (b : Word × Nat) (own : Apart (old, cap) b ∨ cap = 0) :
      DisjointRead old cap b.1 b.2 ∧ DisjointRead b.1 b.2 old cap := by
    rcases own with own | rfl
    · exact ⟨own.reads, own.symm.reads⟩
    · exact ⟨fun _ _ => Nat.zero_le _, fun _ lt => absurd lt (by simp)⟩
  have mem (some : cap ≠ 0) : (old, cap) ∈ scriptBlocks old cap ++ mine := by
    rw [blocks_some some]
    exact List.mem_cons_self
  have slotBlock (o : Word) (j : Nat) (fit : (o + 65760#64).toNat + j ≤ 67616) :
      Apart (old, cap) (sp + o, j) ∨ cap = 0 := by
    by_cases none : cap = 0
    · exact .inr none
    · exact .inl ((work.away _ (mem none)).mono_right (frame.slot o j fit))
  rw [area, h.vector]
  refine ⟨by decide, ?_, ?_, ⟨DisjointRead.atOffsets sp (by decide),
    DisjointRead.atOffsets sp (by decide), DisjointRead.atOffsets sp (by decide)⟩,
    ⟨(blocks (sp + 18446744073709551520#64, 88) (slotBlock _ _ (by decide))).2,
      (blocks (sp + 184#64, 8) (slotBlock _ _ (by decide))).2,
      (blocks (sp + 180#64, 4) (slotBlock _ _ (by decide))).2⟩,
    (blocks (sp + 288#64, 24) (slotBlock _ _ (by decide))).1,
    (room.store 288#64 24 (by decide)).apart ex, slotGap 288#64 24 (by decide), ?_, ?_⟩
  · have low := room.write.1
    intro zero
    have : sp - BitVec.ofNat 64 65760 + word 66048 = 0 := by
      rw [← zero, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have := congrArg BitVec.toNat this
    rw [BitVec.toNat_add, show (word 66048).toNat = 66048 by decide] at this
    change _ = 0 at this
    omega
  · have := h.payload.small
    omega
  · by_cases none : cap = 0
    · subst none
      exact fun _ _ => Nat.zero_le _
    have small := h.payload.small
    exact (ses.writable work (r := (old, cap)) ⟨_, List.mem_cons_of_mem _ (mem none), .refl⟩
      (by dsimp only; omega)).apart ex
  · by_cases none : cap = 0
    · subst none
      exact fun _ _ => Nat.zero_le _
    exact (h.apart (old, cap) (by rw [blocks_some none]; exact List.mem_singleton_self _)).reads

/-- A payload that fits is copied into the old block. -/
theorem readFits (ses : Session p H lib S base fs) (frame : StackFrame S 65760 1856 sp)
    (h : TokenCall p H fs sp g m back ptr old cap prev bytes u) (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) k)
    (fits : (Output.payload bytes).length ≤ cap)
    (next : ∀ v, CallSite sp fs g back v →
      Changes (spots sp tokenSlots ++ scriptBlocks old cap) u.mem v.mem →
      TokenRead sp ptr old cap bytes v → Served p lib post v) :
    Served p lib post u := by
  have room := frame.room ses (by decide)
  have link := h.call.link
  obtain ⟨area, top, entry, guard, caller, access⟩ := reader_entry (it := 184#64) (op := 180#64)
    (by decide) (ses.code work) h.call room ses.tls (frame.guard ses) h.iter h.opcode h.stop
    h.cursor h.gap h.read (lt_of_le_of_lt h.small (by decide)) h.data
  have space := h.space ses frame work area
  have header : Output.Header u.mem (u.regs 1) old (old + word prev.length) (old + word cap) := by
    rw [h.vector]
    exact ⟨h.payload.first, h.payload.last, h.payload.stop⟩
  have small := h.payload.small
  have mem (some : cap ≠ 0) : (old, cap) ∈ scriptBlocks old cap ++ mine := by
    rw [blocks_some some]
    exact List.mem_cons_self
  have blockGap {a : Word} {j : Nat} (own : H.Owned base a j) :
      DisjointRead old cap a j := by
    by_cases none : cap = 0
    · subst none
      exact fun _ _ => Nat.zero_le _
    exact (work.foreign (r := (a, j)) own (mem none)).reads
  have slotGap : DisjointRead old cap (sp + 18446744073709551608#64) 8 := by
    by_cases none : cap = 0
    · subst none
      exact fun _ _ => Nat.zero_le _
    exact ((work.away _ (mem none)).mono_right (frame.slot 18446744073709551608#64 8
      (by decide))).reads
  have target : UserSpan p.writable old (Output.payload bytes).length := by
    by_cases none : cap = 0
    · have : (Output.payload bytes).length = 0 := by omega
      rw [this]
      exact ⟨old.isLt.le, fun _ lt => absurd lt (by simp)⟩
    · exact ses.writable work (r := (old, _)) ⟨_, List.mem_cons_of_mem _ (mem none), .head fits⟩
        (by dsimp only; omega)
  have vecGap : DisjointRead (sp + 288#64) 24 (fs + 40#64) 8 :=
    ((ses.away.mono (frame.slot 288#64 24 (by decide)))).reads
  have run := GetOp.checked_withRoom (f := u.flags) (fs := fs) entry space header fits
    ⟨guard, h.vector ▸ vecGap, blockGap ses.guard⟩
    ⟨caller, by rw [h.vector, top]; exact DisjointRead.atOffsets sp (by decide),
      top ▸ slotGap⟩ access
    (by
      rw [h.vector]
      exact ⟨room.load 288#64 24 (by decide), by
        simpa [BitVec.add_assoc] using room.store 296#64 8 (by decide)⟩)
    target (by rw [link]; exact user)
  have call := h.call
  have df := h.direction
  have eqs := And.intro h.iter (And.intro h.opcode h.vector)
  obtain ⟨pc, r, f, m1, fs1⟩ := u
  obtain ⟨rfl, rfl, -, top1, kept⟩ := call
  dsimp only at *
  obtain ⟨b, v, path, -, last, pc, tls2, ⟨r4, r3, r5, r12, r13, r14, r15⟩, same, holds, result⟩ :=
    run
  have path : CheckedTrace p _ v := path.tail last
  rw [eqs.1, eqs.2.1] at result
  rw [eqs.2.2] at holds same
  refine .code path (next v ⟨pc.trans link, ?_, ?_, tls2, path.direction.trans df⟩ ?_
    ⟨result, ⟨holds.1.1, holds.1.2.1, holds.1.2.2, fits, small, h.payload.null, ?_⟩⟩)
  · rw [r4, top1, BitVec.sub_add_cancel]
  · rw [calleeSaved_all] at kept ⊢
    exact ⟨r3.trans kept.1, r5.trans kept.2.1, r12.trans kept.2.2.1, r13.trans kept.2.2.2.1,
      r14.trans kept.2.2.2.2.1, r15.trans kept.2.2.2.2.2⟩
  · refine changes_of_reads fun x gap => same x 1 ?_
    have spot (o : Word × Nat) (own : o ∈ tokenSlots) : DisjointRead (sp + o.1) o.2 x 1 :=
      gap _ (List.mem_append_left _ (List.mem_map.mpr ⟨o, own, rfl⟩))
    rw [area]
    refine ⟨⟨?_, spot (184#64, 8) (by simp [tokenSlots]), spot (180#64, 4) (by simp [tokenSlots])⟩,
      spot (288#64, 24) (by simp [tokenSlots]), ?_⟩
    · have := (spot (18446744073709547416#64, 4200) (by simp [tokenSlots])).storeField 4104 88
        (by decide)
      rwa [BitVec.add_assoc] at this
    · by_cases none : cap = 0
      · subst none
        exact fun _ _ => Nat.zero_le _
      exact gap (old, cap) (List.mem_append_right _ (by
        rw [blocks_some none]; exact List.mem_singleton_self _))
  · exact slice_of_bytes (by omega) holds.2

end BtcLean.Impl.ISA.X86.Interpreter
