import BtcLean.Impl.ISA.X86.OneByte
import BtcLean.Impl.ISA.X86.OpEndTail

/-!
  # The length fields in scriptOpEnd on x86-64

  PUSHDATA1, PUSHDATA2 and PUSHDATA4 have one, two and four length bytes. The
  routine tests that these bytes exist before it loads them.

  Checked claims:
  * Each of the three opcodes ends after its length field and its payload.
  * A truncated field gives minus one, and no byte after the script is read.
-/

namespace BtcLean.Impl.ISA.X86.OpEnd

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored word_value)
open BtcLean.Impl.ISA.Spend (nextCursor)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link src : Word} {depth pos k : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {code : List UInt8}

/-- Two offsets add up. -/
theorem succ (a b : Nat) : word a + BitVec.ofNat 64 b = word (a + b) := by
  rw [word, word, ← BitVec.ofNat_add]

private theorem remainder (inside : pos < code.length) :
    word (code.length - pos) - 1 = word (code.length - (pos + 1)) := by
  rw [show (1 : Word) = word 1 from rfl, word_sub (by omega)]
  congr 1

private theorem ahead : word pos + (src + 1) = src + word (pos + 1) := by
  rw [BitVec.add_comm, BitVec.add_assoc, BitVec.add_comm 1, show (1 : Word) = word 1 from rfl,
    word, word, word, ← BitVec.ofNat_add]

/-- The length field is complete, and `rdx` holds its value. -/
theorem field (h : Kept p H layout sp g depth I start first [(8, 8, link)] 0 s.mem)
    (text : Linked p I start (here, btcdAMD64ScriptOpEnd)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 246) sp g s)
    (total : s.regs 1 = word code.length) (cursor : s.regs 3 = word (pos + 1 + k))
    (width : s.regs 2 = readLE s.mem (src + word (pos + 1)) k) (stored : Stored src code s.mem)
    (inside : pos < code.length) (form : Prefix code[pos] k) (fit : pos + 1 + k ≤ code.length)
    (small : code.length < 2 ^ 31) :
    CheckedArrives p s (Reads p H sp g depth I start first link (nextCursor code pos)) := by
  obtain ⟨bound, next⟩ := Spend.nextCursor_prefixed (m := s.mem) (src := src) inside form stored
  have done := tail h text user canonical run total cursor
    (n := (readLE s.mem (src + word (pos + 1)) k).toNat)
    (width.trans (by simp [word])) fit small (bound fit)
  rw [next]
  simpa only [fit, true_and] using done

/-- PUSHDATA1 needs one length byte. -/
theorem one (h : Kept p H layout sp g depth I start first [(8, 8, link)] 0 s.mem)
    (text : Linked p I start (here, btcdAMD64ScriptOpEnd)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 71) sp g s)
    (base : s.regs 0 = src) (total : s.regs 3 = word code.length) (cursor : s.regs 7 = word pos)
    (after : s.regs 2 = word (pos + 1)) (stored : Stored src code s.mem)
    (live : Span p.readable src code.length) (inside : pos < code.length)
    (form : code[pos] = 0x4c) (small : code.length < 2 ^ 31) :
    CheckedArrives p s (Reads p H sp g depth I start first link (nextCursor code pos)) := by
  have linked := text
  have ex := text.1
  have text := text.now h.frame
  have pref : Prefix code[pos] 1 := .inl ⟨form, rfl⟩
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [total, cursor, word_sub inside.le]
  rw [remainder inside, word_signed (by omega)]
  by_cases fit : pos + 1 + 1 ≤ code.length
  · rw [ite_eq_right (by simp; omega)]
    go_step text run [after]
    rw [ite_eq_right (above_words (by omega) (by omega))]
    go_step text 246 run [cursor, base]
    rw [ahead]
    refine ⟨user.read (live.field (pos + 1) 1 (by omega)), ?_⟩
    refine field (k := 1) (s := ⟨_, _, _, s.mem, s.fsBase⟩) h linked user canonical ?_ rfl
      (succ pos 2) rfl stored inside pref fit small
    exact ⟨rfl, run.stack, run.thread, run.low, run.high⟩
  rw [ite_eq_left (by simp; omega), (Spend.nextCursor_prefixed inside pref stored).2,
    ite_eq_right (by omega)]
  refine fails (k := 108) (s := ⟨_, _, _, s.mem, s.fsBase⟩) h linked user canonical ?_ (by decide)
  exact ⟨rfl, run.stack, run.thread, run.low, run.high⟩

/-- PUSHDATA2 needs two length bytes. -/
theorem two (h : Kept p H layout sp g depth I start first [(8, 8, link)] 0 s.mem)
    (text : Linked p I start (here, btcdAMD64ScriptOpEnd)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 123) sp g s)
    (base : s.regs 0 = src) (total : s.regs 3 = word code.length) (cursor : s.regs 7 = word pos)
    (after : s.regs 2 = word (pos + 1)) (stored : Stored src code s.mem)
    (live : Span p.readable src code.length) (inside : pos < code.length)
    (form : code[pos] = 0x4d) (small : code.length < 2 ^ 31) :
    CheckedArrives p s (Reads p H sp g depth I start first link (nextCursor code pos)) := by
  have linked := text
  have ex := text.1
  have text := text.now h.frame
  have pref : Prefix code[pos] 2 := .inr (.inl ⟨form, rfl⟩)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [total, cursor, word_sub inside.le]
  rw [remainder inside, word_signed (by omega)]
  by_cases fit : pos + 1 + 2 ≤ code.length
  · rw [ite_eq_right (by change ¬decide (_ < (2 : Int)) = true; simp; omega)]
    go_step text run [after]
    rw [ite_eq_right (above_words (by omega) (by omega))]
    go_step text run [cursor]
    rw [show word pos + 2 = word (pos + 2) from succ pos 2,
      ite_eq_right (above_words (by omega) (by omega))]
    go_step text 246 run [cursor, base]
    rw [ahead]
    refine ⟨user.read (live.field (pos + 1) 2 (by omega)), ?_⟩
    refine field (k := 2) (s := ⟨_, _, _, s.mem, s.fsBase⟩) h linked user canonical ?_ rfl
      (succ pos 3) rfl stored inside pref fit small
    exact ⟨rfl, run.stack, run.thread, run.low, run.high⟩
  rw [ite_eq_left (by change decide (_ < (2 : Int)) = true; simp; omega),
    (Spend.nextCursor_prefixed inside pref stored).2,
    ite_eq_right (by omega)]
  refine fails (k := 180) (s := ⟨_, _, _, s.mem, s.fsBase⟩) h linked user canonical ?_ (by decide)
  exact ⟨rfl, run.stack, run.thread, run.low, run.high⟩

/-- PUSHDATA4 needs four length bytes. -/
theorem four (h : Kept p H layout sp g depth I start first [(8, 8, link)] 0 s.mem)
    (text : Linked p I start (here, btcdAMD64ScriptOpEnd)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 189) sp g s)
    (base : s.regs 0 = src) (total : s.regs 3 = word code.length) (cursor : s.regs 7 = word pos)
    (after : s.regs 2 = word (pos + 1)) (stored : Stored src code s.mem)
    (live : Span p.readable src code.length) (inside : pos < code.length)
    (form : code[pos] = 0x4e) (small : code.length < 2 ^ 31) :
    CheckedArrives p s (Reads p H sp g depth I start first link (nextCursor code pos)) := by
  have linked := text
  have ex := text.1
  have text := text.now h.frame
  have pref : Prefix code[pos] 4 := .inr (.inr ⟨form, rfl⟩)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [total, cursor, word_sub inside.le]
  rw [remainder inside, word_signed (by omega)]
  by_cases fit : pos + 1 + 4 ≤ code.length
  · rw [ite_eq_right (by change ¬decide (_ < (4 : Int)) = true; simp; omega)]
    go_step text run [after]
    rw [ite_eq_right (above_words (by omega) (by omega))]
    go_step text run [cursor]
    rw [show word pos + 2 = word (pos + 2) from succ pos 2,
      ite_eq_right (above_words (by omega) (by omega))]
    go_step text run [cursor]
    rw [show word pos + 3 = word (pos + 3) from succ pos 3,
      ite_eq_right (above_words (by omega) (by omega))]
    go_step text run [cursor]
    rw [show word pos + 4 = word (pos + 4) from succ pos 4,
      ite_eq_right (above_words (by omega) (by omega))]
    go_step text 246 run [cursor, base]
    rw [ahead]
    refine ⟨user.read (live.field (pos + 1) 4 (by omega)), ?_⟩
    refine field (k := 4) (s := ⟨_, _, _, s.mem, s.fsBase⟩) h linked user canonical ?_ rfl
      (succ pos 5) (Next.readFour _ _) stored inside pref fit small
    exact ⟨rfl, run.stack, run.thread, run.low, run.high⟩
  rw [ite_eq_left (by change decide (_ < (4 : Int)) = true; simp; omega),
    (Spend.nextCursor_prefixed inside pref stored).2,
    ite_eq_right (by omega)]
  refine fails (k := 269) (s := ⟨_, _, _, s.mem, s.fsBase⟩) h linked user canonical ?_ (by decide)
  exact ⟨rfl, run.stack, run.thread, run.low, run.high⟩

end BtcLean.Impl.ISA.X86.OpEnd
