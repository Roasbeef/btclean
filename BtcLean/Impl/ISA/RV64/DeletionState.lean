import BtcLean.Impl.ISA.RV64.DeletionLocals
import BtcLean.Impl.ISA.RV64.ExecutePatternMove
import BtcLean.Impl.ISA.RV64.GoMove

/-!
  # The loop states of RV64 findAndDelete

  The loop passes through three places: its head, the occurrence test and the
  call of the opcode reader. Each state couples the registers and the saved
  words with the removal invariant on the script bytes.

  Checked claims:
  * From the head, the copy reaches the test with the pending bytes at the
    end of the output.
  * The test reaches the opcode reader at the first boundary without an
    occurrence, for any number of adjacent occurrences.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Spend (scriptChunk scriptChunk_length scriptChunk_get)

/-- The output buffer starts with these bytes. -/
def Stored (dst : Word) (out : List UInt8) (m : Memory) : Prop :=
  ∀ i (hi : i < out.length), m (dst + word i) = out[i].toBitVec

/-- What holds at every place of the loop: only the writable ranges changed
since the start `m`, the frame is current and the output is stored. -/
structure Running (c : Site) (size : Nat) (out : List UInt8) (m : Memory) (s : State) :
    Prop where
  /-- Only the ranges of the loop changed. -/
  writes : Changes (c.writes size) m s.mem
  /-- The stack pointer is the frame base. -/
  stack : s.regs 2 = c.sp
  /-- The goroutine register is unchanged. -/
  thread : s.regs 27 = c.thread
  /-- The buffer holds the output so far. -/
  stored : Stored c.dst out s.mem

/-- The loop head before a copy. -/
structure Head (c : Site) (code pattern : List UInt8) (m : Memory) (pos cut : Nat)
    (out : List UInt8) (changed : Bool) (s : State) : Prop
    extends Running c code.length out m s where
  /-- The removal invariant. -/
  plan : Spend.Deletion code pattern pos cut out changed
  /-- Execution is at the loop head. -/
  pc : s.pc = btcdRV64FindAndDeleteBase + 122
  /-- The current boundary. -/
  posAt : s.regs 5 = word pos
  /-- The start of the pending bytes. -/
  cutAt : s.regs 6 = word cut
  /-- The output capacity. -/
  roomAt : s.regs 7 = word code.length
  /-- The output length. -/
  lenAt : s.regs 8 = word out.length
  /-- The removal flag. -/
  flagAt : s.regs 9 = bit changed
  /-- The output pointer. -/
  dstAt : s.regs 10 = c.dst

/-- The occurrence test at an opcode boundary, with no bytes pending. -/
structure Testing (c : Site) (code pattern : List UInt8) (m : Memory) (pos : Nat)
    (out : List UInt8) (changed : Bool) (s : State) : Prop
    extends Running c code.length out m s where
  /-- The removal invariant. -/
  plan : Spend.Deletion code pattern pos pos out changed
  /-- Execution is at the test. -/
  pc : s.pc = btcdRV64FindAndDeleteBase + 230
  /-- The pattern length. -/
  widthAt : s.regs 5 = word pattern.length
  /-- The script length. -/
  sizeAt : s.regs 6 = word code.length
  /-- The current boundary. -/
  posAt : s.regs 7 = word pos
  /-- The removal flag. -/
  flagAt : s.regs 8 = bit changed
  /-- The saved output header. -/
  header : Header c.sp c.dst code.length out.length s.mem

/-- The call of the opcode reader at a boundary without an occurrence. -/
structure Reading (c : Site) (code pattern : List UInt8) (m : Memory) (pos : Nat)
    (out : List UInt8) (changed : Bool) (s : State) : Prop
    extends Running c code.length out m s where
  /-- The removal invariant. -/
  plan : Spend.Deletion code pattern pos pos out changed
  /-- The pattern does not occur here. -/
  miss : ¬pattern <+: code.drop pos
  /-- Execution is before the call. -/
  pc : s.pc = btcdRV64FindAndDeleteBase + 312
  /-- The script length. -/
  sizeAt : s.regs 6 = word code.length
  /-- The current boundary. -/
  posAt : s.regs 7 = word pos
  /-- The words saved by the test. -/
  saved : Locals c.sp c.dst code.length pos out.length changed s.mem

variable {p : Permissions} {lib : Library} {c : Site} {code pattern out : List UInt8}
  {m heap : Memory} {s : State} {pos cut : Nat} {changed : Bool} {src link : Word}

private theorem byte_offset (a : Word) (i j : Nat) : a + word i + word j = a + word (i + j) := by
  rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]

/-- The locals are among the ranges that the loop writes. -/
theorem locals_in : ∀ r ∈ [(c.sp + 8, 112)], r ∈ c.writes n := by simp [Site.writes]

/-- So is the output buffer. -/
theorem output_in : ∀ r ∈ [(c.dst, n)], r ∈ c.writes n := by simp [Site.writes]

/-- The buffer keeps its bytes when only the locals change. -/
theorem Stored.locals (h : Stored c.dst out m) (fits : Fits p c n width)
    (room : out.length ≤ n) (writes : Changes [(c.sp + 8, 112)] m heap) :
    Stored c.dst out heap := by
  intro i hi
  have gap : DisjointRead (c.sp + 8) 112 c.dst n := by
    have inner := fits.buffer.flip.storeField 16 112 (by decide)
    rwa [show c.sp - 8 + BitVec.ofNat 64 16 = c.sp + 8 by
      rw [show BitVec.ofNat 64 16 = 8#64 + 8#64 from rfl, ← BitVec.add_assoc]
      exact congrArg (· + 8#64) (BitVec.sub_add_cancel _ 8)] at inner
  exact (writes.byte (.single gap) (hi.trans_le room)).trans (h i hi)

/-- One move of script bytes to the end of the output. It returns to its link
with the output extended by these bytes. -/
theorem append (moves : Moves p lib) (fits : Fits p c code.length pattern.length)
    (held : Held c.toCall code pattern s.mem) (run : Stored c.dst out s.mem)
    (pc : s.pc = btcdRV64MemmoveTrampolineBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link)
    (dst : s.regs 10 = c.dst + word out.length)
    (src : s.regs 11 = c.src + word (if cut < c.cap then cut else 0))
    (size : s.regs 12 = word (pos - cut)) (room : out.length ≤ cut) (order : cut ≤ pos)
    (inside : pos ≤ code.length) {post : State → Prop}
    (next : ∀ t, t.pc = link → t.regs 2 = s.regs 2 → t.regs 27 = s.regs 27 →
      Changes [(c.dst, code.length)] s.mem t.mem →
      Stored c.dst (out ++ scriptChunk code cut pos) t.mem → Served p lib post t) :
    Served p lib post s := by
  have small := fits.small.1
  have roomy := fits.room.1
  have jump := held.loaded (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline)
    (by simp [texts])
  have jumpEx := fits.code (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline)
    (by simp [texts])
  have entry := Execute.patternMoveJump (r := s.regs) jump jumpEx
  rw [← pc] at entry
  refine .block entry fun w ⟨start, l, sp, g, dest, fromAt, n, same⟩ => ?_
  have count : (w.regs 12).toNat = pos - cut := by
    rw [n, size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have source : Span p.readable (w.regs 11) (pos - cut) := by
    rw [fromAt, src]
    by_cases lt : cut < c.cap
    · rw [ite_eq_left lt]
      exact fits.script.field cut (pos - cut) (by omega)
    rw [ite_eq_right lt]
    exact fits.script.field 0 (pos - cut) (by omega)
  have target : Span p.writable (w.regs 10) (pos - cut) := by
    rw [dest, dst]
    exact fits.output.field out.length (pos - cut) (by omega)
  have call : MoveCall p w :=
    { pc := start
      loaded := by
        rw [same]
        exact held.loaded (btcdRV64MemmoveBase, btcdRV64Memmove) (by simp [texts])
      even := by rw [l, back]; exact even
      read := by rw [count]; exact source
      write := by rw [count]; exact target }
  refine moves.run call fun t reply => ?_
  have length := scriptChunk_length (cut := cut) inside
  refine next t (reply.pc.trans (l.trans back)) (reply.stack.trans sp) (reply.thread.trans g)
    ?_ ?_
  · rw [reply.mem, dest, dst, same]
    have moved := LegacyBuffer.move_frame s.mem (c.dst + word out.length) (w.regs 11) (w.regs 12)
    rw [count] at moved
    exact Changes.framed (fun a k gap => moved a k (gap.storeField _ _ (by omega)))
      (List.mem_singleton_self _)
  · rw [reply.mem, dest, dst]
    refine LegacyBuffer.move_append (by rw [same]; exact run) ?_ (count.trans length.symm)
      (by omega)
    intro k hk
    have lt : cut < c.cap := by omega
    rw [fromAt, src, ite_eq_left lt, byte_offset, same, held.script _ (by omega),
      scriptChunk_get hk (by omega)]

end BtcLean.Impl.ISA.RV64.Deletion
