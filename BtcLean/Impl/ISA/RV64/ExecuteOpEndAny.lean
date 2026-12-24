import BtcLean.Impl.ISA.RV64.ExecuteOpEndStart
import BtcLean.Impl.ISA.Spend.NextCursor

/-!
  # The RV64 opcode boundary reader on an arbitrary script

  The deletion loop calls scriptOpEnd with a script slice and an offset. The
  routine reads one opcode, an optional length field, and compares the
  payload length with the bytes that remain.

  Checked claims:
  * For every script below 2^31 bytes and every offset in it, the routine
    returns the next Script boundary, or minus one if there is none.
  * All 256 opcodes and all truncated length fields and payloads are covered.
  * No byte outside the script is read and memory is unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Spend (nextCursor cursorWord)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp src : Word}
  {code : List UInt8} {size start n pos k : Nat}

/-- The routine's answer at the saved link of the deletion loop. -/
def OpEndAnswer (r : Nat → Word) (m : Memory) (sp : Word) (next : Option Nat) (t : State) :
    Prop :=
  t.pc = btcdRV64FindAndDeleteBase + 324 ∧ t.mem = m ∧ t.regs 2 = sp + 8 ∧
    t.regs 27 = r 27 ∧ t.regs 10 = cursorWord next

private theorem linkEven : btcdRV64FindAndDeleteBase + 324 &&& ~~~1 =
    btcdRV64FindAndDeleteBase + 324 := by decide

/-- The last test compares the payload length with the bytes after the
length field. It returns the sum or minus one. -/
theorem opEndFit (mapped : Mapped btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd m)
    (ex : TextAccess p btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd.size)
    (read : DataAccess p.readable sp 8) (stack : r 2 = sp)
    (saved : readLE m sp 8 = btcdRV64FindAndDeleteBase + 324)
    (total : r 11 = word size) (cursor : r 6 = word start) (width : r 5 = word n)
    (fit : start ≤ size) (small : size < 2 ^ 31) (bound : n < 2 ^ 32) :
    RunToRet (some p) ⟨btcdRV64ScriptOpEndBase + 286, r, m⟩
      (OpEndAnswer r m sp (if start + n ≤ size then some (start + n) else none)) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64ScriptOpEndBase
      btcdRV64ScriptOpEnd.size) := Need.some.mpr ex
  rv_block mapped
  rw [total, cursor, width, word_sub fit, word_signed (by omega), word_signed (by omega)]
  by_cases room : start + n ≤ size
  · rw [ite_eq_left (by simp; omega)]
    rv_block mapped
    rw [stack, saved]
    exact ⟨read, linkEven, rfl, rfl, rfl, by
      simp [put_apply, room, cursorWord, cursor, width, word, BitVec.ofNat_add]⟩
  rw [ite_eq_right (by simp; omega)]
  rv_block mapped
  rw [stack, saved]
  exact ⟨read, linkEven, rfl, rfl, rfl, by simp [put_apply, room, cursorWord]⟩

private theorem byte_word (x : UInt8) : x.toBitVec.zeroExtend 64 = word x.toNat :=
  (BitVec.ofNat_toNat 64 x.toBitVec).symm

private theorem indexed {i total : Nat} (lt : i < total) (small : total < 2 ^ 31) :
    ¬decide ((word total).toNat ≤ (word i).toNat) = true := by
  rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  simpa using lt

private theorem word_succ (a b : Nat) : word a + BitVec.ofNat 64 b = word (a + b) := by
  rw [word, word, ← BitVec.ofNat_add]

private theorem word_step (a b : Nat) :
    src + word a + BitVec.ofNat 64 b = src + word (a + b) := by
  rw [BitVec.add_assoc, word_succ]

private theorem read_two (a : Word) :
    readLE m a 2 = readLE m (a + 1) 1 <<< 8 ||| readLE m a 1 := by
  rw [readByte, readByte, BitVec.or_comm]
  change 0 ||| (m (a + 0)).zeroExtend 64 <<< 0 ||| (m (a + 1)).zeroExtend 64 <<< 8 = _
  rw [show a + 0 = a from BitVec.add_zero a, BitVec.shiftLeft_zero]
  exact congrArg (· ||| _) BitVec.zero_or

private theorem read_four (a : Word) :
    readLE m a 4 = readLE m (a + 3) 1 <<< 24 ||| (readLE m (a + 2) 1 <<< 16 |||
      (readLE m (a + 1) 1 <<< 8 ||| readLE m a 1)) := by
  rw [← read_two, readByte, readByte]
  change readLE m a 2 ||| (m (a + 2)).zeroExtend 64 <<< 16 |||
    (m (a + 3)).zeroExtend 64 <<< 24 = _
  rw [BitVec.or_comm, BitVec.or_comm (readLE m a 2)]

/-- The length field is complete and the payload length is its value. -/
theorem opEndField (mapped : Mapped btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd m)
    (ex : TextAccess p btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd.size)
    (read : DataAccess p.readable sp 8) (stack : r 2 = sp)
    (saved : readLE m sp 8 = btcdRV64FindAndDeleteBase + 324)
    (total : r 11 = word code.length) (cursor : r 6 = word (pos + 1 + k))
    (width : r 5 = readLE m (src + word (pos + 1)) k)
    (script : ∀ i (hi : i < code.length), m (src + word i) = code[i].toBitVec)
    (inside : pos < code.length) (form : Prefix code[pos] k) (fit : pos + 1 + k ≤ code.length)
    (small : code.length < 2 ^ 31) :
    RunToRet (some p) ⟨btcdRV64ScriptOpEndBase + 286, r, m⟩
      (OpEndAnswer r m sp (nextCursor code pos)) := by
  obtain ⟨bound, next⟩ := Spend.nextCursor_prefixed (m := m) (src := src) inside form script
  have run := opEndFit mapped ex read stack saved total cursor
    (n := (readLE m (src + word (pos + 1)) k).toNat)
    (width.trans (by simp [word])) fit small (bound fit)
  rw [next]
  simpa only [fit, true_and] using run

/-- PUSHDATA1 needs one length byte. -/
theorem opEndOne (mapped : Mapped btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd m)
    (ex : TextAccess p btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd.size)
    (read : DataAccess p.readable sp 8) (stack : r 2 = sp)
    (saved : readLE m sp 8 = btcdRV64FindAndDeleteBase + 324)
    (base : r 10 = src) (total : r 11 = word code.length) (cursor : r 13 = word pos)
    (after : r 6 = word (pos + 1)) (opcode : r 5 = 76)
    (script : ∀ i (hi : i < code.length), m (src + word i) = code[i].toBitVec)
    (live : Span p.readable src code.length) (inside : pos < code.length)
    (form : code[pos] = 0x4c) (small : code.length < 2 ^ 31) :
    RunToRet (some p) ⟨btcdRV64ScriptOpEndBase + 78, r, m⟩
      (OpEndAnswer r m sp (nextCursor code pos)) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64ScriptOpEndBase
      btcdRV64ScriptOpEnd.size) := Need.some.mpr ex
  have pref : Prefix code[pos] 1 := .inl ⟨form, rfl⟩
  rv_block mapped
  rw [opcode, ite_eq_right (by decide)]
  rv_block mapped
  rw [total, cursor, word_sub inside.le, remainder inside]
  by_cases fit : pos + 1 + 1 ≤ code.length
  · rw [ite_eq_right (by
      rw [word_signed (by omega)]
      change ¬decide ((0 : Int) ≥ _) = true
      simp; omega)]
    rv_block mapped
    rw [total, after, ite_eq_right (indexed (by omega) small)]
    rv_block mapped
    rw [base, after, cursor]
    refine ⟨⟨Nat.mod_one _, live.field (pos + 1) 1 (by omega)⟩, ?_⟩
    refine opEndField mapped ex read stack saved total ?_ rfl script inside pref fit small
    exact word_succ pos 2
  rw [ite_eq_left (by
    rw [word_signed (by omega)]
    change decide ((0 : Int) ≥ _) = true
    simp; omega)]
  rv_block mapped
  rw [stack, saved, (Spend.nextCursor_prefixed inside pref script).2, ite_eq_right (by omega)]
  exact ⟨read, linkEven, rfl, rfl, rfl, rfl⟩

/-- PUSHDATA2 needs two length bytes, read separately. -/
theorem opEndTwo (mapped : Mapped btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd m)
    (ex : TextAccess p btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd.size)
    (read : DataAccess p.readable sp 8) (stack : r 2 = sp)
    (saved : readLE m sp 8 = btcdRV64FindAndDeleteBase + 324)
    (base : r 10 = src) (total : r 11 = word code.length) (cursor : r 13 = word pos)
    (after : r 6 = word (pos + 1)) (opcode : r 5 = 77)
    (script : ∀ i (hi : i < code.length), m (src + word i) = code[i].toBitVec)
    (live : Span p.readable src code.length) (inside : pos < code.length)
    (form : code[pos] = 0x4d) (small : code.length < 2 ^ 31) :
    RunToRet (some p) ⟨btcdRV64ScriptOpEndBase + 78, r, m⟩
      (OpEndAnswer r m sp (nextCursor code pos)) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64ScriptOpEndBase
      btcdRV64ScriptOpEnd.size) := Need.some.mpr ex
  have pref : Prefix code[pos] 2 := .inr (.inl ⟨form, rfl⟩)
  rv_block mapped
  rw [opcode, ite_eq_left (by decide)]
  rv_block mapped
  rw [opcode, ite_eq_right (by decide)]
  rv_block mapped
  rw [total, cursor, word_sub inside.le, remainder inside, word_signed (by omega)]
  by_cases fit : pos + 1 + 2 ≤ code.length
  · rw [ite_eq_right (by
      change ¬decide (_ < (2 : Int)) = true
      simp; omega)]
    rv_block mapped
    rw [total, after, ite_eq_right (indexed (by omega) small)]
    rv_block mapped
    rw [total, cursor, show word pos + 2 = word (pos + 2) from word_succ pos 2,
      ite_eq_right (indexed (by omega) small)]
    rv_block mapped
    rw [base, after]
    refine ⟨⟨Nat.mod_one _, live.field (pos + 1) 1 (by omega)⟩, ?_⟩
    rw [BitVec.add_comm (word (pos + 2)) src]
    refine ⟨⟨Nat.mod_one _, live.field (pos + 2) 1 (by omega)⟩, ?_⟩
    refine opEndField mapped ex read stack saved total ?_ ?_ script inside pref fit small
    · exact (congrArg (· + 3) cursor).trans (word_succ pos 3)
    rw [read_two, show src + word (pos + 1) + 1 = src + word (pos + 2) from word_step _ 1]
    rfl
  rw [ite_eq_left (by
    change decide (_ < (2 : Int)) = true
    simp; omega)]
  rv_block mapped
  rw [stack, saved, (Spend.nextCursor_prefixed inside pref script).2, ite_eq_right (by omega)]
  exact ⟨read, linkEven, rfl, rfl, rfl, rfl⟩

/-- PUSHDATA4 needs four length bytes, read separately. -/
theorem opEndFour (mapped : Mapped btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd m)
    (ex : TextAccess p btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd.size)
    (read : DataAccess p.readable sp 8) (stack : r 2 = sp)
    (saved : readLE m sp 8 = btcdRV64FindAndDeleteBase + 324)
    (base : r 10 = src) (total : r 11 = word code.length) (cursor : r 13 = word pos)
    (after : r 6 = word (pos + 1)) (opcode : r 5 = 78)
    (script : ∀ i (hi : i < code.length), m (src + word i) = code[i].toBitVec)
    (live : Span p.readable src code.length) (inside : pos < code.length)
    (form : code[pos] = 0x4e) (small : code.length < 2 ^ 31) :
    RunToRet (some p) ⟨btcdRV64ScriptOpEndBase + 78, r, m⟩
      (OpEndAnswer r m sp (nextCursor code pos)) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64ScriptOpEndBase
      btcdRV64ScriptOpEnd.size) := Need.some.mpr ex
  have pref : Prefix code[pos] 4 := .inr (.inr ⟨form, rfl⟩)
  rv_block mapped
  rw [opcode, ite_eq_left (by decide)]
  rv_block mapped
  rw [opcode, ite_eq_left (by decide)]
  rv_block mapped
  rw [total, cursor, word_sub inside.le, remainder inside, word_signed (by omega)]
  by_cases fit : pos + 1 + 4 ≤ code.length
  · rw [ite_eq_right (by
      change ¬decide (_ < (4 : Int)) = true
      simp; omega)]
    rv_block mapped
    rw [total, after, ite_eq_right (indexed (by omega) small)]
    rv_block mapped
    rw [total, cursor, show word pos + 2 = word (pos + 2) from word_succ pos 2,
      ite_eq_right (indexed (by omega) small)]
    rv_block mapped
    rw [base, after]
    refine ⟨⟨Nat.mod_one _, live.field (pos + 1) 1 (by omega)⟩, ?_⟩
    rw [BitVec.add_comm (word (pos + 2)) src]
    refine ⟨⟨Nat.mod_one _, live.field (pos + 2) 1 (by omega)⟩, ?_⟩
    rw [total, cursor, show word pos + 3 = word (pos + 3) from word_succ pos 3,
      ite_eq_right (indexed (by omega) small)]
    rv_block mapped
    rw [base, BitVec.add_comm (word (pos + 3)) src]
    refine ⟨⟨Nat.mod_one _, live.field (pos + 3) 1 (by omega)⟩, ?_⟩
    rw [total, cursor, show word pos + 4 = word (pos + 4) from word_succ pos 4,
      ite_eq_right (indexed (by omega) small)]
    rv_block mapped 286
    rw [base, BitVec.add_comm (word (pos + 4)) src]
    refine ⟨⟨Nat.mod_one _, live.field (pos + 4) 1 (by omega)⟩, ?_⟩
    refine opEndField mapped ex read stack saved total ?_ ?_ script inside pref fit small
    · exact (congrArg (· + 5) cursor).trans (word_succ pos 5)
    rw [read_four, show src + word (pos + 1) + 1 = src + word (pos + 2) from word_step _ 1,
      show src + word (pos + 1) + 2 = src + word (pos + 3) from word_step _ 2,
      show src + word (pos + 1) + 3 = src + word (pos + 4) from word_step _ 3]
    rfl
  rw [ite_eq_left (by
    change decide (_ < (4 : Int)) = true
    simp; omega)]
  rv_block mapped
  rw [stack, saved, (Spend.nextCursor_prefixed inside pref script).2, ite_eq_right (by omega)]
  exact ⟨read, linkEven, rfl, rfl, rfl, rfl⟩

/-- From its first test, the routine reads the opcode at the offset and
returns the boundary after that token. -/
theorem opEndAny (mapped : Mapped btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd m)
    (ex : TextAccess p btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd.size)
    (read : DataAccess p.readable sp 8) (stack : r 2 = sp)
    (saved : readLE m sp 8 = btcdRV64FindAndDeleteBase + 324)
    (base : r 10 = src) (total : r 11 = word code.length) (cursor : r 13 = word pos)
    (script : ∀ i (hi : i < code.length), m (src + word i) = code[i].toBitVec)
    (live : Span p.readable src code.length) (inside : pos ≤ code.length)
    (small : code.length < 2 ^ 31) :
    RunToRet (some p) ⟨btcdRV64ScriptOpEndBase + 42, r, m⟩
      (OpEndAnswer r m sp (nextCursor code pos)) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64ScriptOpEndBase
      btcdRV64ScriptOpEnd.size) := Need.some.mpr ex
  rv_block mapped
  rw [total, cursor, word_signed (by omega), word_signed (by omega)]
  by_cases last : pos = code.length
  · rw [ite_eq_left (by simp; omega)]
    rv_block mapped
    rw [stack, saved, Spend.nextCursor_end last.ge]
    exact ⟨read, linkEven, rfl, rfl, rfl, rfl⟩
  have lt : pos < code.length := by omega
  rw [ite_eq_right (by simp; omega)]
  rv_block mapped
  rw [total, cursor, ite_eq_right (indexed lt small)]
  rv_block mapped
  rw [base, cursor, readByte, script pos lt, byte_word]
  refine ⟨⟨Nat.mod_one _, live.field pos 1 (by omega)⟩, ?_⟩
  have byte := code[pos].toNat_lt
  by_cases single : 78 < code[pos].toNat
  · rw [ite_eq_left (by
      rw [word_signed (by omega)]
      change decide ((78 : Int) < _) = true
      simpa using single)]
    rv_block mapped
    rw [stack, saved, Spend.nextCursor_single lt single]
    exact ⟨read, linkEven, rfl, rfl, rfl, by
      simp [put_apply, cursorWord, word, BitVec.ofNat_add]⟩
  rw [ite_eq_right (by
    rw [word_signed (by omega)]
    change ¬decide ((78 : Int) < _) = true
    simpa using single)]
  rv_block mapped
  by_cases direct : code[pos].toNat ≤ 75
  · rw [ite_eq_left (by
      rw [word_signed (by omega)]
      change decide (_ < (76 : Int)) = true
      simp; omega)]
    rw [Spend.nextCursor_direct lt direct]
    refine opEndFit mapped ex read stack saved total ?_ rfl (by omega) small (by omega)
    simp [put_apply, word, BitVec.ofNat_add]
  rw [ite_eq_right (by
    rw [word_signed (by omega)]
    change ¬decide (_ < (76 : Int)) = true
    simp; omega)]
  have three : code[pos] = 0x4c ∨ code[pos] = 0x4d ∨ code[pos] = 0x4e := by
    have value : code[pos].toNat = 76 ∨ code[pos].toNat = 77 ∨ code[pos].toNat = 78 := by omega
    simp only [← UInt8.toNat_inj]
    exact value
  rcases three with one | two | four
  · exact opEndOne mapped ex read stack saved base total cursor (word_succ pos 1)
      (by rw [one]; rfl) script live lt one small
  · exact opEndTwo mapped ex read stack saved base total cursor (word_succ pos 1)
      (by rw [two]; rfl) script live lt two small
  exact opEndFour mapped ex read stack saved base total cursor (word_succ pos 1)
    (by rw [four]; rfl) script live lt four small

end BtcLean.Impl.ISA.RV64.Execute
