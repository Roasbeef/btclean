import BtcLean.Impl.ISA.RV64.GoSlice
import BtcLean.Impl.ISA.RV64.DeletionSite
import BtcLean.Impl.ISA.RV64.NextSuccessAccess

/-!
  # One call of RV64 removeOpcodeRaw at arbitrary addresses

  The separator filter walks a script with the linked tokenizer. This module
  names the addresses of one call, the ranges that its frame and the
  tokenizer write, and the memory facts that every loop step needs.

  Checked claims:
  * The facts depend only on bytes that the caller owns.
  * Writes to the frame and to the tokenizer's link slot keep them.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (codeApart)

set_option maxRecDepth 32768

/-- The addresses that the caller chooses for one call. -/
structure Call where
  /-- The base of the 192-byte frame. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link of the call. -/
  back : Word
  /-- The first byte of the script. -/
  src : Word
  /-- The capacity of the script slice. -/
  cap : Nat

/-- The code that the loop runs, and the entries of the byte move and the
allocation. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64RemoveOpcodeRawBase, btcdRV64RemoveOpcodeRaw),
    (btcdRV64NextBase, btcdRV64Next),
    (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline),
    (btcdRV64MemmoveBase, btcdRV64Memmove),
    (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline),
    (btcdRV64MakeSliceBase, btcdRV64MakeSlice)]

/-- The ranges that a loop step writes in the stack area: the link slot of the
tokenizer and the locals. The return link and the arguments are not among
them. -/
def Call.writes (c : Call) : List (Word × Nat) := [(c.sp - 104, 8), (c.sp + 8, 184)]

/-- Every byte that the call reads outside the stack has this property. -/
structure Reads (K : Word → Prop) (c : Call) (size : Nat) : Prop where
  /-- The script. -/
  script : Span K c.src size
  /-- The stack bound of the goroutine. -/
  guard : Span K (c.thread + 16) 8
  /-- The pointer to the opcode table. -/
  slot : Span K btcdRV64Slot 8
  /-- The opcode table. -/
  records : Span K btcdRV64OpcodesBase (256 * 32)
  /-- The table of success opcodes. -/
  hits : Span K btcdRV64SuccessBase 256
  /-- The write barrier flag. -/
  barrier : Span K btcdRV64Barrier 4
  /-- The descriptor of the byte type. -/
  type : Span K btcdRV64ByteTypeBase btcdRV64ByteType.size

/-- A byte lies outside the stack area of the call: the tokenizer's frame, the
routine's frame and the argument slots. -/
def Call.Off (c : Call) (x : Word) : Prop := 329 ≤ (x - (c.sp - 104)).toNat

/-- A byte that the call leaves to its caller. It lies outside both frames and
the argument slots. The caller's own link slot, between the frame and the
argument slots, is such a byte. -/
def Call.Spared (c : Call) (x : Word) : Prop :=
  296 ≤ (x - (c.sp - 104)).toNat ∧ 25 ≤ (x - (c.sp + 200)).toNat

/-- The permissions and distances that the caller provides for a script of the
given length. -/
structure Frame (p : Permissions) (c : Call) (size : Nat) : Prop where
  /-- The frame is eight-byte aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The return link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The stack area can be written. -/
  write : Span p.writable (c.sp - 104) 329
  /-- The stack area can be read. -/
  read : Span p.readable (c.sp - 104) 329
  /-- All other inputs can be read. -/
  reads : Reads p.readable c size
  /-- The stack bound is aligned. -/
  guardAligned : (c.thread + 16).toNat % 8 = 0
  /-- The script fits its capacity, which is a valid Go slice capacity. -/
  room : size ≤ c.cap ∧ c.cap < 2 ^ 63
  /-- The script length is in the range of the tokenizer. -/
  small : size < 2 ^ 31
  /-- All linked code is executable. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size
  /-- The other inputs lie outside the stack area. -/
  away : Reads c.Off c size

/-- The memory contents that hold at every step of the loop. -/
structure Held (c : Call) (code : List UInt8) (m : Memory) : Prop where
  /-- The script slice holds the script. -/
  script : ∀ i (hi : i < code.length), m (c.src + word i) = code[i].toBitVec
  /-- The frame base holds the return link. -/
  link : readLE m c.sp 8 = c.back
  /-- The first argument slot holds the script pointer. -/
  srcSlot : readLE m (c.sp + 200) 8 = c.src
  /-- The second slot holds the script length. -/
  sizeSlot : readLE m (c.sp + 208) 8 = word code.length
  /-- The third slot holds the script capacity. -/
  capSlot : readLE m (c.sp + 216) 8 = word c.cap
  /-- The fourth slot holds the separator opcode. -/
  opSlot : readLE m (c.sp + 224) 1 = 171
  /-- The tokenizer has stack space. -/
  guard : (readLE m (c.thread + 16) 8).toNat < c.sp.toNat
  /-- The opcode tables hold their initial values. -/
  tables : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The write barrier is off. -/
  barrier : readLE m btcdRV64Barrier 4 = 0
  /-- The descriptor of the byte type is loaded. -/
  type : Mapped btcdRV64ByteTypeBase btcdRV64ByteType m
  /-- All linked code is loaded. -/
  loaded : ∀ t ∈ texts, Mapped t.1 t.2 m

variable {p : Permissions} {c : Call} {code : List UInt8} {m heap : Memory} {K : Word → Prop}
  {a : Word} {size n : Nat}

/-- The opcode tables depend only on the bytes of the three tables. -/
theorem tables_kept (same : ∀ x, K x → heap x = m x) (slot : Span K btcdRV64Slot 8)
    (records : Span K btcdRV64OpcodesBase (256 * 32)) (hits : Span K btcdRV64SuccessBase 256)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase) :
    LiveTables heap btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase := by
  refine ⟨(read_kept same slot).trans live.1, fun op => ?_⟩
  obtain ⟨name, width, hit⟩ := live.2 op
  have small := op.toBitVec.isLt
  have index : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toBitVec.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have place : record btcdRV64OpcodesBase op =
      btcdRV64OpcodesBase + BitVec.ofNat 64 (op.toBitVec.toNat * 32) := by
    rw [record, index, BitVec.ofNat_mul]
    rfl
  have row : Span K (record btcdRV64OpcodesBase op) 32 := by
    rw [place]
    exact records.field _ _ (by omega)
  refine ⟨?_, (read_kept same (row.field 24 8 (by decide))).trans width, ?_⟩
  · have first := same _ (row.2 0 (by decide))
    rw [show record btcdRV64OpcodesBase op + BitVec.ofNat 64 0 = record btcdRV64OpcodesBase op from
      BitVec.add_zero _] at first
    exact first.trans name
  rw [index]
  rw [index] at hit
  exact (same _ (hits.2 _ small)).trans hit

/-- The memory facts depend only on the inputs, the return link, the argument
slots and the code. -/
theorem Held.kept (held : Held c code m) (same : ∀ x, K x → heap x = m x)
    (reads : Reads K c code.length) (link : Span K c.sp 8) (args : Span K (c.sp + 200) 25)
    (text : ∀ t ∈ texts, Span K t.1 t.2.size) : Held c code heap where
  script i hi := (same _ (reads.script.2 i hi)).trans (held.script i hi)
  link := (read_kept same link).trans held.link
  srcSlot := by
    have slot := read_kept same (args.field 0 8 (by decide))
    rw [show c.sp + 200 + BitVec.ofNat 64 0 = c.sp + 200 from BitVec.add_zero _] at slot
    exact slot.trans held.srcSlot
  sizeSlot := by
    have slot := read_kept same (args.field 8 8 (by decide))
    rw [BitVec.add_assoc] at slot
    exact slot.trans held.sizeSlot
  capSlot := by
    have slot := read_kept same (args.field 16 8 (by decide))
    rw [BitVec.add_assoc] at slot
    exact slot.trans held.capSlot
  opSlot := by
    have slot := read_kept same (args.field 24 1 (by decide))
    rw [BitVec.add_assoc] at slot
    exact slot.trans held.opSlot
  guard := by rw [read_kept same reads.guard]; exact held.guard
  tables := tables_kept same reads.slot reads.records reads.hits held.tables
  barrier := (read_kept same reads.barrier).trans held.barrier
  type i hi := (same _ (reads.type.2 i hi)).trans (held.type i hi)
  loaded t mem i hi := (same _ ((text t mem).2 i hi)).trans (held.loaded t mem i hi)

/-- A range in the stack area, given by its distance from the frame base. -/
theorem Frame.stack {P : Word → Prop} (area : Span P (c.sp - 104) 329) (off n : Nat)
    (fits : 104 + off + n ≤ 329) : Span P (c.sp + BitVec.ofNat 64 off) n := by
  have inner := area.field (104 + off) n (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc,
    show c.sp - 104 + BitVec.ofNat 64 104 = c.sp from BitVec.sub_add_cancel _ 104] at inner

/-- The frame and the argument slots. -/
theorem Frame.whole {P : Word → Prop} (area : Span P (c.sp - 104) 329) : Span P c.sp 225 := by
  simpa using Frame.stack area 0 225 (by decide)

/-- A byte outside the stack area is not written by a loop step. -/
theorem Call.off_outside {x : Word} (off : c.Off x) : Outside c.writes x := by
  intro r mem
  simp only [Call.writes, List.mem_cons, List.not_mem_nil, or_false] at mem
  unfold Call.Off at off
  have bound := c.sp.isLt
  have place := x.isLt
  rcases mem with rfl | rfl <;>
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at off ⊢ <;>
    omega

/-- A byte that belongs to the caller is not written by a loop step. -/
theorem Call.spared_outside {x : Word} (off : c.Spared x) : Outside c.writes x := by
  intro r mem
  simp only [Call.writes, List.mem_cons, List.not_mem_nil, or_false] at mem
  have low := off.1
  have bound := c.sp.isLt
  have place := x.isLt
  rcases mem with rfl | rfl <;>
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at low ⊢ <;>
    omega

/-- The return link and the arguments are not written either. -/
theorem Call.slot_outside {off : Nat} (outer : off < 8 ∨ 192 ≤ off ∧ off < 225) :
    Outside c.writes (c.sp + BitVec.ofNat 64 off) := by
  intro r mem
  simp only [Call.writes, List.mem_cons, List.not_mem_nil, or_false] at mem
  have bound := c.sp.isLt
  rcases mem with rfl | rfl <;>
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat] <;>
    omega

/-- The stack area contains no executable byte. -/
theorem Frame.codeAway (frame : Frame p c size) {t : Word × Array (BitVec 8)} (mem : t ∈ texts) :
    DisjointRead (c.sp - 104) 329 t.1 t.2.size :=
  codeApart frame.write (frame.code t mem).2

/-- A loop step in the stack area keeps the memory facts. -/
theorem Held.after (held : Held c code m) (frame : Frame p c code.length)
    (writes : Changes c.writes m heap) : Held c code heap := by
  have away := frame.away
  have wide {b : Word} {k : Nat} (h : Span c.Off b k) : Span (Outside c.writes) b k :=
    h.mono fun _ => Call.off_outside
  have low : Span (Outside c.writes) c.sp 8 :=
    ⟨by have := (Frame.whole frame.write).1; omega, fun i hi => Call.slot_outside (.inl hi)⟩
  have high : Span (Outside c.writes) (c.sp + 200) 25 := by
    refine ⟨(Frame.stack frame.write 200 25 (by decide)).1, fun i hi => ?_⟩
    rw [BitVec.add_assoc, show (200 : Word) = BitVec.ofNat 64 200 from rfl, ← BitVec.ofNat_add]
    exact Call.slot_outside (.inr ⟨by omega, by omega⟩)
  exact held.kept writes ⟨wide away.script, wide away.guard, wide away.slot, wide away.records,
    wide away.hits, wide away.barrier, wide away.type⟩ low high fun t mem =>
      wide ⟨(frame.code t mem).2.1, fun i hi => frame.codeAway mem i hi⟩

end BtcLean.Impl.ISA.RV64.Separators
