import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.Spend.ScriptDeletion
import BtcLean.Impl.ISA.RV64.ExecuteMemEqualAny
import BtcLean.Impl.ISA.RV64.ExecuteOpEndAny

/-!
  # One call of RV64 findAndDelete at arbitrary addresses

  The removal loop reads a script and a pattern from two slices, copies the
  retained bytes to a fresh buffer and keeps its cursors in its stack frame.
  This module names the addresses of one call, the ranges it may write and
  the facts that every loop step needs.

  Checked claims:
  * The writable ranges leave both slices, the saved arguments, the return
    link, the stack guard and all linked code unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)

/-- The addresses that the caller chooses for one call. -/
structure Call where
  /-- The base of the 120-byte frame. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link of the call. -/
  back : Word
  /-- The first byte of the script. -/
  src : Word
  /-- The capacity of the script slice. -/
  cap : Nat
  /-- The first byte of the pattern. -/
  ptr : Word

/-- The addresses that stay fixed from the return of the allocation to the
return of the call. -/
structure Site extends Call where
  /-- The first byte of the output buffer. -/
  dst : Word

/-- The code that the loop runs, and the entry of the byte move it calls. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64FindAndDeleteBase, btcdRV64FindAndDelete),
    (btcdRV64ScriptOpEndBase, btcdRV64ScriptOpEnd),
    (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline),
    (btcdRV64MemEqualBase, btcdRV64MemEqual),
    (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline),
    (btcdRV64MemmoveBase, btcdRV64Memmove)]

/-- The ranges that the loop writes. The return link at the frame base and
the argument slots are not among them. -/
def Site.writes (c : Site) (size : Nat) : List (Word × Nat) :=
  [(c.sp - 8, 8), (c.sp + 8, 112), (c.dst, size)]

/-- The permissions and distances that the caller provides for a script and a
pattern of the given lengths. -/
structure Frame (p : Permissions) (c : Call) (size width : Nat) : Prop where
  /-- The frame is eight-byte aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The return link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The frame, the link slot below it and the argument slots above it can be
  written. -/
  write : Span p.writable (c.sp - 8) 176
  /-- They can also be read. -/
  read : Span p.readable (c.sp - 8) 176
  /-- The script can be read. -/
  script : Span p.readable c.src size
  /-- The pattern can be read. -/
  pattern : Span p.readable c.ptr width
  /-- The stack bound can be read. -/
  guard : DataAccess p.readable (c.thread + 16) 8
  /-- The vector flag can be read. -/
  flag : p.readable vectorFlag
  /-- The script fits its capacity, which is a valid Go slice capacity. -/
  room : size ≤ c.cap ∧ c.cap < 2 ^ 63
  /-- Both lengths are in the range of the byte routines. -/
  small : size < 2 ^ 31 ∧ width < 2 ^ 31
  /-- The pattern is not empty. -/
  positive : 0 < width
  /-- All linked code is executable. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size
  /-- The script lies outside the frame area. -/
  scriptAway : DisjointRead (c.sp - 8) 176 c.src size
  /-- The pattern lies outside the frame area. -/
  patternAway : DisjointRead (c.sp - 8) 176 c.ptr width
  /-- The stack bound lies outside the frame area. -/
  guardAway : DisjointRead (c.sp - 8) 176 (c.thread + 16) 8
  /-- The vector flag lies outside the frame area. -/
  flagAway : DisjointRead (c.sp - 8) 176 vectorFlag 1

/-- A caller's frame together with a separate buffer as large as the script. -/
structure Fits (p : Permissions) (c : Site) (size width : Nat) : Prop
    extends Frame p c.toCall size width where
  /-- The buffer can be written. -/
  output : Span p.writable c.dst size
  /-- The buffer lies outside the frame area. -/
  buffer : DisjointRead c.dst size (c.sp - 8) 176
  /-- The buffer lies outside the script. -/
  scriptApart : DisjointRead c.dst size c.src size
  /-- The buffer lies outside the pattern. -/
  patternApart : DisjointRead c.dst size c.ptr width
  /-- The buffer lies outside the stack bound. -/
  guardApart : DisjointRead c.dst size (c.thread + 16) 8
  /-- The buffer does not contain the vector flag. -/
  flagApart : DisjointRead c.dst size vectorFlag 1

/-- The memory contents that hold at every step of the loop. -/
structure Held (c : Call) (code pattern : List UInt8) (m : Memory) : Prop where
  /-- The script slice holds the script. -/
  script : ∀ i (hi : i < code.length), m (c.src + word i) = code[i].toBitVec
  /-- The pattern slice holds the pattern. -/
  push : ∀ i (hi : i < pattern.length), m (c.ptr + word i) = pattern[i].toBitVec
  /-- The frame base holds the return link. -/
  link : readLE m c.sp 8 = c.back
  /-- The first argument slot holds the script pointer. -/
  srcSlot : readLE m (c.sp + 128) 8 = c.src
  /-- The second slot holds the script length. -/
  sizeSlot : readLE m (c.sp + 136) 8 = word code.length
  /-- The third slot holds the script capacity. -/
  capSlot : readLE m (c.sp + 144) 8 = word c.cap
  /-- The fourth slot holds the pattern pointer. -/
  ptrSlot : readLE m (c.sp + 152) 8 = c.ptr
  /-- The fifth slot holds the pattern length. -/
  widthSlot : readLE m (c.sp + 160) 8 = word pattern.length
  /-- The opcode reader has stack space. -/
  guard : (readLE m (c.thread + 16) 8).toNat < c.sp.toNat
  /-- The processor flag selects the scalar comparison. -/
  flag : m vectorFlag = 0
  /-- All linked code is loaded. -/
  loaded : ∀ t ∈ texts, Mapped t.1 t.2 m

variable {p : Permissions} {c : Site} {code pattern : List UInt8} {m heap : Memory}
  {a : Word} {size width n : Nat}

private theorem stack_offset (sp x : Word) : sp - 8 + (8#64 + x) = sp + x := by
  change sp - 8 + (8 + x) = _
  rw [← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- A range outside the frame area and the buffer is never written. -/
theorem Site.clear (frame : DisjointRead (c.sp - 8) 176 a n)
    (buffer : DisjointRead c.dst size a n) : Clear (c.writes size) a n := by
  intro r mem
  simp only [Site.writes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · simpa using frame.storeField 0 8 (by decide)
  · have upper := frame.storeField 16 112 (by decide)
    rwa [show BitVec.ofNat 64 16 = 8#64 + 8 from rfl, stack_offset] at upper
  exact buffer

/-- The return link and the argument slots are never written. -/
theorem Fits.slot (fits : Fits p c size width) (off : Nat)
    (outer : off = 0 ∨ 120 ≤ off ∧ off + 8 ≤ 168) :
    Clear (c.writes size) (c.sp + BitVec.ofNat 64 off) 8 := by
  intro r mem
  simp only [Site.writes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  on_goal 3 =>
    have gap := fits.buffer.field (8 + off) 8 (by omega)
    rwa [BitVec.ofNat_add, stack_offset] at gap
  all_goals
    intro i lt
    have bound := c.sp.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega

/-- A writable range contains no executable byte. -/
theorem codeApart {b : Word} {k : Nat} (write : Span p.writable a n)
    (text : Span p.executable b k) : DisjointRead a n b k := by
  intro i hi
  by_contra! inside
  have bad := write.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (text.2 i hi) bad

/-- The frame proper and the argument slots can be written. -/
theorem Frame.spills {c : Call} (fits : Frame p c size width) : Span p.writable c.sp 168 := by
  have inner := fits.write.field 8 168 (by decide)
  rwa [show BitVec.ofNat 64 8 = (8 : Word) from rfl, BitVec.sub_add_cancel] at inner

/-- The frame proper can be written. -/
theorem Frame.frame {c : Call} (fits : Frame p c size width) : Span p.writable c.sp 120 := by
  simpa using fits.spills.field 0 120 (by decide)

/-- The frame and the argument slots can be read. -/
theorem Frame.slots {c : Call} (fits : Frame p c size width) : Span p.readable c.sp 168 := by
  have inner := fits.read.field 8 168 (by decide)
  rwa [show BitVec.ofNat 64 8 = (8 : Word) from rfl, BitVec.sub_add_cancel] at inner

/-- The loop writes no linked code. -/
theorem Fits.codeClear (fits : Fits p c size width) {t : Word × Array (BitVec 8)}
    (mem : t ∈ texts) : Clear (c.writes size) t.1 t.2.size := by
  have text := (fits.code t mem).2
  intro r inside
  simp only [Site.writes, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl
  · simpa using (codeApart fits.write text).storeField 0 8 (by decide)
  · exact (codeApart fits.frame text).storeField 8 112 (by decide)
  exact codeApart fits.output text

/-- Every step of the loop keeps the memory facts. -/
theorem Held.after (held : Held c.toCall code pattern m)
    (fits : Fits p c code.length pattern.length)
    (writes : Changes (c.writes code.length) m heap) : Held c.toCall code pattern heap := by
  have slot (off : Nat) (outer : off = 0 ∨ 120 ≤ off ∧ off + 8 ≤ 168) :=
    writes.read (fits.slot off outer)
  exact {
    script := fun i hi =>
      (writes.byte (Site.clear fits.scriptAway fits.scriptApart) hi).trans (held.script i hi)
    push := fun i hi =>
      (writes.byte (Site.clear fits.patternAway fits.patternApart) hi).trans (held.push i hi)
    link := by simpa using (slot 0 (by decide)).trans (by simpa using held.link)
    srcSlot := (slot 128 (by decide)).trans held.srcSlot
    sizeSlot := (slot 136 (by decide)).trans held.sizeSlot
    capSlot := (slot 144 (by decide)).trans held.capSlot
    ptrSlot := (slot 152 (by decide)).trans held.ptrSlot
    widthSlot := (slot 160 (by decide)).trans held.widthSlot
    guard := by rw [writes.read (Site.clear fits.guardAway fits.guardApart)]; exact held.guard
    flag := by
      have same := writes.byte (Site.clear fits.flagAway fits.flagApart) (i := 0) (by decide)
      rw [show vectorFlag + word 0 = vectorFlag from BitVec.add_zero _] at same
      exact same.trans held.flag
    loaded := fun t mem => writes.mapped (fits.codeClear mem) (held.loaded t mem) }

end BtcLean.Impl.ISA.RV64.Deletion
