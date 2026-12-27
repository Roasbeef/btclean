import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.RV64.WireLine

/-!
  # The prologue conditions of a serializer routine on RV64

  Every routine checks the stack bound, moves the stack pointer and saves its
  link and arguments. This module derives what the prologue block needs from
  the facts at the entry.

  Checked claims:
  * The facts at the entry give all conditions of the prologue for any frame
    size.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The conditions of the prologue of a routine at `base` with a frame of `k`
bytes and `n` spill bytes. -/
structure Gate (p : Permissions) (H : GoHeap) (S : Spot) (k n : Nat) (base : Word)
    (code : Array (BitVec 8)) (msg : List UInt8) (s : State) : Prop where
  /-- The facts for the new frame. -/
  line : Line p H (S.push k) (k + 8 + n) msg s.mem
  /-- The frame can be written. -/
  write : ∀ l ≤ k + 8 + n, Span p.writable (S.push k).sp l
  /-- The frame can be read. -/
  read : ∀ l ≤ k + 8 + n, Span p.readable (S.push k).sp l
  /-- The frame does not meet the code. -/
  safe : ∀ l ≤ k + 8 + n, DisjointRead (S.push k).sp l base code.size
  /-- The frame is aligned. -/
  aligned : (S.push k).sp.toNat % 8 = 0
  /-- The caller's stack pointer lies above the frame. -/
  top : s.regs 2 = (S.push k).sp + word k
  /-- The stack bound can be read. -/
  guard : DataAccess p.readable (s.regs 27 + 16) 8
  /-- The stack bound allows the frame. -/
  room : (readLE s.mem (s.regs 27 + 16) 8).toNat < (s.regs 2).toNat

variable {p : Permissions} {H : GoHeap} {S : Spot} {k n top l : Nat} {base : Word}
  {code : Array (BitVec 8)} {msg : List UInt8} {s : State}

/-- The facts at the entry give the conditions of the prologue. -/
theorem Line.opens (line : Line p H S top msg s.mem) (stack : s.regs 2 = S.sp)
    (thread : s.regs 27 = S.g) (ex : TextAccess p base code.size) (deep : k ≤ S.depth)
    (pos : 0 < S.depth) (even : k % 8 = 0) (fits : 8 + n ≤ top) :
    Gate p H S k n base code msg s := by
  have low := line.push (k := k) (n := k + 8 + n) deep even (by omega)
  have part {P : Word → Prop} (all : Span P ((S.push k).sp - word (S.push k).depth)
      ((S.push k).depth + (k + 8 + n))) (l : Nat) (le : l ≤ k + 8 + n) :
      Span P (S.push k).sp l := by
    have a := low.frame.held.high (off := 0) (n := l) all (by change 0 + l ≤ k + 8 + n; omega)
    rwa [show ((S.push k).area (k + 8 + n)).sp + word 0 = (S.push k).sp from
      BitVec.add_zero _] at a
  exact {
    line := low
    write := part low.frame.held.write
    read := part low.frame.held.read
    safe := fun l le => codeAway (part low.frame.held.write l le) ex.2
    aligned := low.frame.aligned
    top := stack.trans (S.pop k)
    guard := by rw [thread]; exact ⟨line.frame.guard.1, line.frame.guard.2.1⟩
    room := by rw [thread, stack]; exact line.guard (by omega) }

/-- The table of the writer can be read and names the Write method. -/
theorem Line.method {lib : Library} {d : Nat} {m : Memory} (line : Line p H S top msg m)
    (serves : S.Serves p lib H d) :
    DataAccess p.readable (S.tab + 24) 8 ∧ readLE m (S.tab + 24) 8 = S.entry := by
  obtain ⟨sp, depth, g, tab, o, b, _ | ⟨fee, most⟩, I, start⟩ := S
  · obtain ⟨⟨aligned, read, _⟩, method⟩ := line.table
    change tab.toNat % 8 = 0 at aligned
    refine ⟨⟨?_, read.field 24 8 (by decide)⟩, method⟩
    dsimp only
    rw [BitVec.toNat_add]
    change (_ + 24) % 2 ^ 64 % 8 = 0
    omega
  obtain ⟨-, table, -⟩ := serves
  obtain rfl : tab = SpendImages.btcdRV64WriterITabBase := line.table
  exact ⟨⟨by change (SpendImages.btcdRV64WriterITabBase + 24).toNat % 8 = 0; decide,
    table.1.field 24 8 (by decide +kernel)⟩,
    (Text.readText (by decide +kernel) (table.now line.frame) 24 8 (by decide +kernel)).trans
      (show _ = SpendImages.btcdRV64BufferWriteBase by decide +kernel)⟩

/-- The Write method starts at an even address. -/
theorem Spot.site (S : Spot) : S.entry &&& ~~~1 = S.entry := by
  unfold Spot.entry
  split <;> decide

/-- A larger frame leaves room below the stack pointer. The Go compiler checks
such a frame with an offset. -/
theorem Line.lower (line : Line p H S top msg s.mem) (stack : s.regs 2 = S.sp)
    (thread : s.regs 27 = S.g) (deep : l < S.depth) :
    (readLE s.mem (s.regs 27 + 16) 8).toNat < (s.regs 2 + -(word l)).toNat := by
  have low := line.frame.held.deep
  change H.floor + S.depth ≤ S.sp.toNat at low
  rw [thread, stack, ← BitVec.sub_eq_add_neg]
  have eq : (S.sp - word l).toNat = S.sp.toNat - l := StackArea.below_nat (by omega)
  exact line.guard (by rw [eq]; omega)

end BtcLean.Impl.ISA.RV64.Wire
