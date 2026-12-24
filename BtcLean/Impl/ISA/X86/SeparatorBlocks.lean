import BtcLean.Impl.ISA.X86.SeparatorEntry

/-!
  # The loop blocks of removeOpcodeRaw on x86-64

  The loop reads one opcode at a time. A separator is dropped. Every other
  opcode is appended to the output buffer once there is one.

  Checked claims:
  * Each block saves and reloads the output slice at the same offsets.
  * The compared byte is the first byte of the table entry of the opcode.
-/

namespace BtcLean.Impl.ISA.X86.Separators

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (word_value)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

/-- The saved output slice and the position of the last opcode. -/
abbrev outs (buf len room : Word) (pos : Nat) : Fields :=
  [(168, 8, buf), (48, 8, len), (56, 8, room), (44, 4, word pos)]

/-- The known words after the call of Next that read the opcode `op`. -/
abbrev known (link src : Word) (size cap : Nat) (buf len room : Word) (last pos : Nat)
    (op : UInt8) : Fields :=
  (120, 8, record btcdAMD64OpcodesBase op) :: tokens 80 src size cap pos ++
    (outs buf len room last ++ args link src size cap)

variable {p : Permissions} {H : GoHeap} {sp g link src buf len room : Word}
  {depth size cap pos last cost : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {op : UInt8}

/-- The loop saves its registers and calls Next. -/
theorem invoke (h : Kept p H layout sp g depth I start first
      (tokens 80 src size cap pos ++ args link src size cap) cost s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 168) sp g s) (regs : Loads sp buf len room pos s.regs)
    (small : pos < 2 ^ 32) :
    CheckedArrives p s fun u => ∃ q, Kept p H layout sp g depth I start first
        (tokens 80 src size cap pos ++ (outs buf len room pos ++ args link src size cap)) cost q ∧
      Enters btcdAMD64NextBase (here + 198) sp g q u ∧ u.regs 0 = sp + word 80 := by
  have ex := code.1
  have text := code.now h.frame
  obtain ⟨r2, r6, r8, r9, r10⟩ := regs
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_store user code h text run 56 8 room r9
  go_store user code h text run 48 8 len r10
  go_store user code h text run 168 8 buf r8
  x86_block text
  simp only [zero_add_word, run.stack]
  refine h.put user code 44 4 (x := word pos) (of_decide_eq_true rfl) (by decide)
    (fun q => (RV64.slot_four _ _ _).trans (by rw [r6, half_word small])) fun q0 h text => ?_
  go_forget h (tokens 80 src size cap pos ++ (outs buf len room pos ++ args link src size cap))
  x86_block text
  simp only [run.stack]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, q0, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, r2⟩

/-- The comparison of the opcode byte. -/
private theorem differs (b : BitVec 8) (other : b ≠ 171) :
    (!(b.zeroExtend 64 <<< 56 == (171 : Word) <<< 56)) = true := by
  bv_decide

/-- The published opcode selects one of the two arms. -/
theorem tested (h : Kept p H layout sp g depth I start first
      (known link src size cap buf len room last pos op) cost s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (run : Runs (here + 198) sp g s) (yes : s.regs 0 = 1)
    (access : UserSpan p.readable (record btcdAMD64OpcodesBase op) 1)
    (entry : s.mem (record btcdAMD64OpcodesBase op) = op.toBitVec) :
    CheckedArrives p s fun u => Runs (here + if op = 171 then 233 else 421) sp g u ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have ptr : readLE s.mem (sp + 120) 8 = record btcdAMD64OpcodesBase op :=
    h.holds (120, 8, record btcdAMD64OpcodesBase op) (by field_mem)
  have sep : readLE s.mem (sp + 224) 1 = 171 := h.holds (224, 1, 171) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  rw [yes, ite_eq_right (by decide)]
  x86_block text
  simp only [zero_add_word, add_zero_word, run.stack, BitVec.reduceAdd, ptr, sep]
  refine ⟨h.get user 120 8 (by decide), h.get user 224 1 (by decide), access, ?_⟩
  rw [readByte, entry]
  have done (a : Word) (pc : here + a = here + if op = 171 then 233 else 421)
      (low : (here + a).toNat < 2 ^ 47) (r : Nat → Word) (f : Flags) (r4 : r 4 = s.regs 4)
      (r14 : r 14 = s.regs 14) (r46 : r 46 = s.regs 46) (r47 : r 47 = s.regs 47) :
      CheckedArrives p ⟨here + a, r, f, s.mem, s.fsBase⟩ fun u =>
        Runs (here + if op = 171 then 233 else 421) sp g u ∧ u.mem = s.mem :=
    ⟨low, _, .refl, ⟨pc, r4.trans run.stack, r14.trans run.thread, r46.trans run.low,
      r47.trans run.high⟩, rfl⟩
  by_cases sep : op = 171
  · subst sep
    rw [ite_eq_right (by decide)]
    exact done 233 rfl (by decide) _ _ rfl rfl rfl rfl
  have other : op.toBitVec ≠ 171 := fun eq => sep (UInt8.eq_of_toBitVec_eq eq)
  rw [ite_eq_left (differs _ other)]
  exact done _ (by rw [ite_eq_right sep]; decide) (by decide) _ _ rfl rfl rfl rfl

/-- An opcode before the first separator needs no work. -/
theorem idle (h : Kept p H layout sp g depth I start first
      (known link src size cap 0 len room last pos op) cost s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (run : Runs (here + 421) sp g s) (small : pos < 2 ^ 32) :
    CheckedArrives p s fun u => Runs (here + 168) sp g u ∧ Loads sp 0 len room pos u.regs ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have bufAt : readLE s.mem (sp + 168) 8 = 0 := h.holds (168, 8, 0) (by field_mem)
  have lenAt : readLE s.mem (sp + 48) 8 = len := h.holds (48, 8, len) (by field_mem)
  have roomAt : readLE s.mem (sp + 56) 8 = room := h.holds (56, 8, room) (by field_mem)
  have next : readLE s.mem (sp + 108) 4 = word pos := h.holds (108, 4, word pos) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [bufAt]
  refine ⟨h.get user 168 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [lenAt, roomAt]
  refine ⟨h.get user 56 8 (by decide), h.get user 48 8 (by decide), ?_⟩
  go_step text 168 run []
  go_step text 168 run [next]
  exact ⟨h.get user 108 4 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, move_word small, rfl, rfl, rfl⟩, rfl⟩

/-- After the first separator, a separator is dropped. -/
theorem again (h : Kept p H layout sp g depth I start first
      (known link src size cap buf len room last pos op) cost s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (run : Runs (here + 233) sp g s) (some : buf ≠ 0) (small : pos < 2 ^ 32) :
    CheckedArrives p s fun u => Runs (here + 168) sp g u ∧ Loads sp buf len room pos u.regs ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have bufAt : readLE s.mem (sp + 168) 8 = buf := h.holds (168, 8, buf) (by field_mem)
  have lenAt : readLE s.mem (sp + 48) 8 = len := h.holds (48, 8, len) (by field_mem)
  have roomAt : readLE s.mem (sp + 56) 8 = room := h.holds (56, 8, room) (by field_mem)
  have next : readLE s.mem (sp + 108) 4 = word pos := h.holds (108, 4, word pos) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [bufAt]
  refine ⟨h.get user 168 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some)]
  go_step text run [lenAt, roomAt]
  refine ⟨h.get user 56 8 (by decide), h.get user 48 8 (by decide), ?_⟩
  go_step text 168 run [next]
  exact ⟨h.get user 108 4 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, move_word small, rfl, rfl, rfl⟩, rfl⟩

/-- The first separator asks for a buffer as large as the script. -/
theorem reserve (h : Kept p H layout sp g depth I start first
      (known link src size cap 0 len room last pos op) cost s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 233) sp g s) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64MakeSliceBase (here + 280) sp g s.mem u ∧ u.regs 0 = btcdAMD64ByteTypeBase ∧
        u.regs 3 = word 0 ∧ u.regs 1 = word size := by
  have ex := code.1
  have text := code.now h.frame
  have bufAt : readLE s.mem (sp + 168) 8 = 0 := h.holds (168, 8, 0) (by field_mem)
  have sizeAt : readLE s.mem (sp + 208) 8 = word size := h.holds (208, 8, _) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [bufAt]
  refine ⟨h.get user 168 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [sizeAt]
  exact ⟨h.get user 208 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    (by decide : here + 2304480 = btcdAMD64ByteTypeBase), rfl, rfl⟩

/-- The new buffer takes over the opcodes before the separator. -/
theorem fill (h : Kept p H layout sp g depth I start first
      (known link src size cap 0 len room last pos op) cost s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 280) sp g s) (small : last < 2 ^ 31)
    (inside : last ≤ size ∧ size ≤ cap ∧ cap < 2 ^ 63) :
    CheckedArrives p s fun u => ∃ q, Kept p H layout sp g depth I start first
        (known link src size cap (s.regs 0) (word last) (word size) last pos op) cost q ∧
      Enters btcdAMD64MemmoveBase (here + 389) sp g q u ∧ u.regs 0 = s.regs 0 ∧ u.regs 3 = src ∧
      u.regs 1 = word last := by
  have ex := code.1
  have text := code.now h.frame
  have lastAt : readLE s.mem (sp + 44) 4 = word last := h.holds (44, 4, _) (by field_mem)
  have sizeAt : readLE s.mem (sp + 208) 8 = word size := h.holds (208, 8, _) (by field_mem)
  have capAt : readLE s.mem (sp + 216) 8 = word cap := h.holds (216, 8, _) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [lastAt, capAt]
  rw [move_word (by omega), sign_word small, word_value (by omega), word_value (by omega),
    ite_eq_right (by simpa using inside.1.trans inside.2.1)]
  refine ⟨h.get user 44 4 (by decide), h.get user 216 8 (by decide), ?_⟩
  go_step text run [sizeAt]
  rw [word_value (by omega), word_value (by omega), ite_eq_right (by simpa using inside.1)]
  refine ⟨h.get user 208 8 (by decide), ?_⟩
  go_forget h ((120, 8, record btcdAMD64OpcodesBase op) :: tokens 80 src size cap pos ++
    ((44, 4, word last) :: args link src size cap))
  x86_block text
  go_store user code h text run 56 8 (word size) rfl
  go_store user code h text run 48 8 (word last) rfl
  go_store user code h text run 168 8 (s.regs 0) rfl
  go_forget h (known link src size cap (s.regs 0) (word last) (word size) last pos op)
  have srcAt : readLE _ (sp + 200) 8 = src := h.holds (200, 8, src) (by field_mem)
  go_step text run [srcAt]
  exact ⟨h.get user 200 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The loop continues after the first copy. -/
theorem filled (h : Kept p H layout sp g depth I start first
      (known link src size cap buf len room last pos op) cost s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (run : Runs (here + 389) sp g s) (small : pos < 2 ^ 32) :
    CheckedArrives p s fun u => Runs (here + 168) sp g u ∧ Loads sp buf len room pos u.regs ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have bufAt : readLE s.mem (sp + 168) 8 = buf := h.holds (168, 8, buf) (by field_mem)
  have lenAt : readLE s.mem (sp + 48) 8 = len := h.holds (48, 8, len) (by field_mem)
  have roomAt : readLE s.mem (sp + 56) 8 = room := h.holds (56, 8, room) (by field_mem)
  have next : readLE s.mem (sp + 108) 4 = word pos := h.holds (108, 4, word pos) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 168 run [bufAt, lenAt, roomAt]
  refine ⟨h.get user 224 1 (by decide), h.get user 56 8 (by decide), h.get user 48 8 (by decide),
    h.get user 168 8 (by decide), ?_⟩
  go_step text 168 run [next]
  exact ⟨h.get user 108 4 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, move_word small, rfl, rfl, rfl⟩, rfl⟩

/-- The loop appends an opcode to the buffer. -/
theorem append (h : Kept p H layout sp g depth I start first
      (known link src size cap buf (word k) (word size) last pos op) cost s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 421) sp g s) (some : buf ≠ 0) (small : pos < 2 ^ 31)
    (inside : last < pos ∧ pos ≤ size ∧ size ≤ cap ∧ cap < 2 ^ 63)
    (fits : k + (pos - last) ≤ size) :
    CheckedArrives p s fun u => ∃ q, Kept p H layout sp g depth I start first
        (known link src size cap buf (word (k + (pos - last))) (word size) last pos op) cost q ∧
      Enters btcdAMD64MemmoveBase (here + 613) sp g q u ∧ u.regs 0 = buf + word k ∧
      u.regs 3 = src + word last ∧ u.regs 1 = word (pos - last) := by
  have ex := code.1
  have text := code.now h.frame
  have bufAt : readLE s.mem (sp + 168) 8 = buf := h.holds (168, 8, buf) (by field_mem)
  have lenAt : readLE s.mem (sp + 48) 8 = word k := h.holds (48, 8, _) (by field_mem)
  have roomAt : readLE s.mem (sp + 56) 8 = word size := h.holds (56, 8, _) (by field_mem)
  have next : readLE s.mem (sp + 108) 4 = word pos := h.holds (108, 4, word pos) (by field_mem)
  have lastAt : readLE s.mem (sp + 44) 4 = word last := h.holds (44, 4, _) (by field_mem)
  have srcAt : readLE s.mem (sp + 200) 8 = src := h.holds (200, 8, _) (by field_mem)
  have capAt : readLE s.mem (sp + 216) 8 = word cap := h.holds (216, 8, _) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [bufAt]
  refine ⟨h.get user 168 8 (by decide), ?_⟩
  rw [ite_eq_left (by simpa using some)]
  go_step text run [next, capAt]
  rw [sign_word small, word_value (by omega), word_value (by omega), ite_eq_right (by
    simpa using inside.2.1.trans inside.2.2.1)]
  refine ⟨h.get user 108 4 (by decide), h.get user 216 8 (by decide), ?_⟩
  go_step text run [lastAt]
  rw [move_word (by omega), sign_word (by omega), word_value (by omega), word_value (by omega),
    ite_eq_right (by simpa using inside.1.le)]
  refine ⟨h.get user 44 4 (by decide), ?_⟩
  have total : word k + word (pos - last) = word (k + (pos - last)) := by
    rw [word, word, word, ← BitVec.ofNat_add]
  go_step text run [lenAt, roomAt, srcAt, word_sub inside.1.le, total,
    slice_mask (inside.1.trans_le (inside.2.1.trans inside.2.2.1)) inside.2.2.2]
  rw [word_value (by omega), word_value (by omega), ite_eq_left (by simpa using fits)]
  refine ⟨h.get user 48 8 (by decide), h.get user 200 8 (by decide), h.get user 56 8 (by decide),
    ?_⟩
  go_forget h ((120, 8, record btcdAMD64OpcodesBase op) :: tokens 80 src size cap pos ++
    ((44, 4, word last) :: args link src size cap))
  go_store user code h text run 48 8 (word (k + (pos - last))) rfl
  go_store user code h text run 168 8 buf rfl
  go_store user code h text run 56 8 (word size) rfl
  go_forget h (known link src size cap buf (word (k + (pos - last))) (word size) last pos op)
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl,
    BitVec.add_comm _ _, rfl⟩

/-- The loop continues after a copy. -/
theorem appended (h : Kept p H layout sp g depth I start first
      (known link src size cap buf len room last pos op) cost s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (run : Runs (here + 613) sp g s) (small : pos < 2 ^ 32) :
    CheckedArrives p s fun u => Runs (here + 168) sp g u ∧ Loads sp buf len room pos u.regs ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have bufAt : readLE s.mem (sp + 168) 8 = buf := h.holds (168, 8, buf) (by field_mem)
  have lenAt : readLE s.mem (sp + 48) 8 = len := h.holds (48, 8, len) (by field_mem)
  have roomAt : readLE s.mem (sp + 56) 8 = room := h.holds (56, 8, room) (by field_mem)
  have next : readLE s.mem (sp + 108) 4 = word pos := h.holds (108, 4, word pos) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 168 run [bufAt, lenAt, roomAt]
  refine ⟨h.get user 224 1 (by decide), h.get user 56 8 (by decide), h.get user 48 8 (by decide),
    h.get user 168 8 (by decide), ?_⟩
  go_step text 168 run [next]
  exact ⟨h.get user 108 4 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, move_word small, rfl, rfl, rfl⟩, rfl⟩

/-- After the last opcode the routine returns the buffer. -/
theorem changed (h : Kept p H layout sp g depth I start first
      (outs buf len room last ++ args link src size cap) cost s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 198) sp g s) (no : s.regs 0 = 0)
    (some : buf ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 200) g u ∧
      u.regs 0 = buf ∧ u.regs 3 = len ∧ u.regs 1 = room ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have bufAt : readLE s.mem (sp + 168) 8 = buf := h.holds (168, 8, buf) (by field_mem)
  have lenAt : readLE s.mem (sp + 48) 8 = len := h.holds (48, 8, len) (by field_mem)
  have roomAt : readLE s.mem (sp + 56) 8 = room := h.holds (56, 8, room) (by field_mem)
  have link' : readLE s.mem (sp + 192#64) 8 = link := h.holds (192, 8, link) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  rw [no, ite_eq_left (by decide)]
  go_step text run [bufAt]
  refine ⟨h.get user 168 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some)]
  go_step text run [lenAt, roomAt, link']
  exact ⟨h.get user 48 8 (by decide), h.get user 56 8 (by decide), h.get user 184 8 (by decide),
    h.get user 192 8 (by decide), canonical, ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    by and_intros <;> trivial⟩

/-- A script without separators is returned as it is. -/
theorem unchanged (h : Kept p H layout sp g depth I start first
      (outs 0 len room last ++ args link src size cap) cost s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 198) sp g s) (no : s.regs 0 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 200) g u ∧
      u.regs 0 = src ∧ u.regs 3 = word size ∧ u.regs 1 = word cap ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have bufAt : readLE s.mem (sp + 168) 8 = 0 := h.holds (168, 8, 0) (by field_mem)
  have srcAt : readLE s.mem (sp + 200) 8 = src := h.holds (200, 8, src) (by field_mem)
  have sizeAt : readLE s.mem (sp + 208) 8 = word size := h.holds (208, 8, _) (by field_mem)
  have capAt : readLE s.mem (sp + 216) 8 = word cap := h.holds (216, 8, _) (by field_mem)
  have link' : readLE s.mem (sp + 192#64) 8 = link := h.holds (192, 8, link) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  rw [no, ite_eq_left (by decide)]
  go_step text run [bufAt]
  refine ⟨h.get user 168 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [srcAt, sizeAt, capAt, link']
  exact ⟨h.get user 200 8 (by decide), h.get user 208 8 (by decide), h.get user 216 8 (by decide),
    h.get user 184 8 (by decide), h.get user 192 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, by and_intros <;> trivial⟩

end BtcLean.Impl.ISA.X86.Separators
