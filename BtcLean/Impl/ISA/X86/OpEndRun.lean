import BtcLean.Impl.ISA.X86.OpEndField

/-!
  # The opcode reader of FindAndDelete on x86-64

  scriptOpEnd takes a script slice and an offset. It reads one opcode and an
  optional length field.

  Checked claims:
  * For every script below 2^31 bytes and every offset in it, the routine
    returns the next Script boundary, or minus one if there is none.
  * All 256 opcodes and all truncated length fields and payloads are covered.
  * The routine reads no byte outside the script.
-/

namespace BtcLean.Impl.ISA.X86.OpEnd

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored word_value)
open BtcLean.Impl.ISA.Spend (nextCursor)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link src : Word} {depth pos : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {code : List UInt8}

private theorem byte_word (x : UInt8) : x.toBitVec.zeroExtend 64 = word x.toNat :=
  (BitVec.ofNat_toNat 64 x.toBitVec).symm

/-- From its first test the routine reads the opcode at the offset. -/
theorem body (h : Kept p H layout sp g depth I start first [(8, 8, link)] 0 s.mem)
    (text : Linked p I start (here, btcdAMD64ScriptOpEnd)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 9) sp g s)
    (base : s.regs 0 = src) (total : s.regs 3 = word code.length) (cursor : s.regs 7 = word pos)
    (stored : Stored src code s.mem) (live : Span p.readable src code.length)
    (inside : pos ≤ code.length) (small : code.length < 2 ^ 31) :
    CheckedArrives p s (Reads p H sp g depth I start first link (nextCursor code pos)) := by
  have linked := text
  have ex := text.1
  have text := text.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [total, cursor]
  rw [word_signed (by omega), word_signed (by omega)]
  by_cases last : pos = code.length
  · rw [ite_eq_left (by simp; omega), Spend.nextCursor_end last.ge]
    refine fails (k := 283) (s := ⟨_, _, _, s.mem, s.fsBase⟩) h linked user canonical ?_ (by decide)
    exact ⟨rfl, run.stack, run.thread, run.low, run.high⟩
  have lt : pos < code.length := by omega
  rw [ite_eq_right (by simp; omega)]
  go_step text run []
  rw [ite_eq_right (above_words lt (by omega))]
  go_step text run [base, cursor]
  have opcode : readLE s.mem (src + word pos) 1 = word code[pos].toNat := by
    rw [readByte, stored pos lt, byte_word]
  have link' : readLE s.mem (sp + 8) 8 = link := h.holds (8, 8, link) (by field_mem)
  have byte := code[pos].toNat_lt
  rw [opcode]
  refine ⟨user.read (live.field pos 1 (by omega)), ?_⟩
  by_cases single : 78 < code[pos].toNat
  · rw [ite_eq_left (by
      rw [word_signed (by omega)]
      change decide ((78 : Int) < _) = true
      simpa using single)]
    go_step text run [link']
    exact ⟨by simpa [word] using h.get user 0 8 (by decide), h.get user 8 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, by
        rw [Spend.nextCursor_single lt single]
        simp [put_apply, Spend.cursorWord, word, BitVec.ofNat_add], h⟩
  rw [ite_eq_right (by
    rw [word_signed (by omega)]
    change ¬decide ((78 : Int) < _) = true
    simpa using single)]
  go_step text run []
  rw [word_signed (by omega)]
  by_cases direct : code[pos].toNat ≤ 75
  · rw [ite_eq_right (by
      change ¬decide ((76 : Int) ≤ _) = true
      simp; omega), Spend.nextCursor_direct lt direct]
    go_step text 246 run [total]
    refine tail (s := ⟨_, _, _, s.mem, s.fsBase⟩) h linked user canonical ?_ rfl
      (succ pos 1) rfl (by omega) small (by omega)
    exact ⟨rfl, run.stack, run.thread, run.low, run.high⟩
  rw [ite_eq_left (by
    change decide ((76 : Int) ≤ _) = true
    simp; omega)]
  have three : code[pos] = 0x4c ∨ code[pos] = 0x4d ∨ code[pos] = 0x4e := by
    have value : code[pos].toNat = 76 ∨ code[pos].toNat = 77 ∨ code[pos].toNat = 78 := by omega
    simp only [← UInt8.toNat_inj]
    exact value
  rcases three with byte | byte | byte
  · rw [byte]
    x86_block text
    refine one (s := ⟨_, _, _, s.mem, s.fsBase⟩) h linked user canonical ?_ base total cursor
      (succ pos 1) stored live lt byte small
    exact ⟨rfl, run.stack, run.thread, run.low, run.high⟩
  · rw [byte]
    x86_block text
    x86_block text
    refine two (s := ⟨_, _, _, s.mem, s.fsBase⟩) h linked user canonical ?_ base total cursor
      (succ pos 1) stored live lt byte small
    exact ⟨rfl, run.stack, run.thread, run.low, run.high⟩
  rw [byte]
  x86_block text
  x86_block text
  refine four (s := ⟨_, _, _, s.mem, s.fsBase⟩) h linked user canonical ?_ base total cursor
    (succ pos 1) stored live lt byte small
  exact ⟨rfl, run.stack, run.thread, run.low, run.high⟩

/-- Every run of scriptOpEnd returns the next boundary of the script. -/
theorem opEnd_run (enter : GoEnter p H depth 16 here btcdAMD64ScriptOpEnd I start s)
    (text : Linked p I start (here, btcdAMD64ScriptOpEnd)) (user : Canonical p)
    (deep : 8 ≤ depth) (source : Source p H ⟨s.regs 4, depth, 16⟩ s.mem src code.length)
    (stored : Stored src code s.mem) (inside : pos ≤ code.length) (small : code.length < 2 ^ 31)
    (base : s.regs 0 = src) (total : s.regs 3 = word code.length) (cursor : s.regs 7 = word pos) :
    CheckedArrives p s fun t => Back s t ∧ t.regs 0 = Spend.cursorWord (nextCursor code pos) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 8)] 0 s.mem t.mem := by
  have kept := Kept.opening (L := layout) (d := 0) enter deep (by decide)
  have linked := text
  have ex := text.1
  have text := text.now kept.frame
  have inner : Source p H ⟨s.regs 4 - word 8, 0, layout.top⟩ s.mem src code.length :=
    source.callee (k := 8) enter.frame.held deep (show 8 + 8 + 8 ≤ 8 + 16 by decide)
  dsimp only at text ex
  have down : s.regs 4 - 8 = s.regs 4 - word 8 + word 0 := by rw [word, word]; bv_decide
  refine from_pc enter.run.pc ?_
  x86_block text
  rw [down]
  refine kept.put user linked 0 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 kept text => ?_
  x86_block text
  simp only [zero_add_word]
  refine kept.put user linked 16 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q1 kept text => ?_
  have kept := kept.forget (l' := [(8, 8, readLE s.mem (s.regs 4) 8)]) fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    field_mem
  refine arrives_mono (body (s := ⟨_, _, _, q1, s.fsBase⟩) kept linked user enter.canonical
    ⟨rfl, rfl, enter.run.thread, enter.run.low, enter.run.high⟩ base total cursor
    (fun i hi => (kept.same inner i hi).trans (stored i hi)) source.1 inside small)
    fun t ⟨run, value, kept⟩ => ⟨?_, value, Kept.close enter kept deep⟩
  rwa [show s.regs 4 - word 8 + word 16 = s.regs 4 + 8 by rw [word, word]; bv_decide] at run

end BtcLean.Impl.ISA.X86.OpEnd
