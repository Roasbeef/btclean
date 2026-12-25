import BtcLean.Impl.ISA.X86.PayToHashOver
import BtcLean.Impl.ISA.X86.PayToHashTrail

/-!
  # The end of a script in the loop of btcd's engine on x86-64

  Checked claims:
  * After the last opcode of a script, the frames and the engine are as the end
    of a script needs them.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (EngineKept scriptCount)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (World Site Cursor Passed base loopArea)
open BtcLean.Impl.ISA.X86.NewEngine (child)
open BtcLean.Impl.ISA.X86.PayToHash.Tail (here layout links)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I J : Word → Prop} {k : Site} {c : Cursor} {t : State}
  {v : View} {m heap : Memory} {vm main : Word} {cost : Nat}

/-- The fields of the engine that no opcode changes. -/
abbrev View.fixed (v : View) : Fields :=
  [(0, 4, v.flags), (8, 8, v.tx 0), (16, 8, v.tx 1), (24, 8, v.tx 2), (32, 8, v.tx 3),
    (40, 8, v.tx 4), (48, 8, v.tx 5), (56, 8, v.tx 6), (64, 8, v.tx 7), (72, 8, v.input),
    (88, 8, 0), (80, 2, 0), (82, 1, 1), (128, 8, v.list), (144, 8, v.limit),
    (168, 8, v.separator), (264, 8, v.saved.1), (272, 8, v.saved.2.1), (280, 8, v.saved.2.2),
    (392, 8, 0)]

/-- They are among the known fields. -/
theorem fixed_sub (v : View) (none : v.cache = 0) (plain : v.program = 0) :
    ∀ q ∈ v.fixed, q ∈ v.fields main := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [none, plain]

/-- They keep their values during a script. -/
theorem View.along (h : Holds m vm v.fixed) (t : Trail p H vm I J cost m heap) :
    Holds heap vm v.fixed := by
  intro q mem
  rw [← h q mem]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact t.engine _ _ (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
      (by dsimp only; decide)

/-- The fields of the engine behind the opcode before the cursor. -/
def View.at (v : View) (c : Cursor) (seen : Word) : View :=
  { v with
    count := scriptCount c.index, index := c.index, ordinal := c.ordinal, items := c.items
    counted := word c.count, script := (c.data, word c.bytes.length, c.cap), offset := word c.pos
    seen := seen, cache := 0, fault := 0, program := 0 }

/-- The place of the tokenizer as a word. -/
theorem place_word {x : Word} {n : Nat} (at_ : Btcd.RiscV.Tokenizer.signed32 x = n)
    (small : x.toNat < 2 ^ 32) (few : n < 2 ^ 31) : x = word n := by
  unfold Btcd.RiscV.Tokenizer.signed32 at at_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, Nat.mod_eq_of_lt small] at at_
  rw [word, BitVec.toNat_ofNat]
  split at at_ <;> omega

/-- A read of four bytes has no higher bits. -/
theorem four (m : Memory) (x : Word) : (readLE m x 4).toNat < 2 ^ 32 := by
  rw [← Next.readFour, BitVec.toNat_setWidth]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)

/-- Step tests the outcome of the last opcode. -/
theorem _root_.BtcLean.Impl.ISA.X86.Execute.Passed.runs (h : Passed p H I k c t) :
    Runs (here + 331) (base k.old) k.g t ∧ t.regs 0 = 0 := by
  obtain ⟨pc, sp, thread, -, lo, hi, r0⟩ := h.step.entry
  exact ⟨⟨pc, sp, thread, lo, hi⟩, r0⟩

/-- The frames of Step, the loop and Execute. -/
theorem _root_.BtcLean.Impl.ISA.X86.Execute.Passed.frames (h : Passed p H I k c t) :
    Kept p H layout (base k.old) k.g k.depth I t.mem t.mem (links (base k.old) k.vm k.bp k.ra) 0
      t.mem := by
  refine ⟨h.world.frame, .refl, ?_, by
    simp only [List.mem_cons, BitVec.ofNat_eq_ofNat, List.not_mem_nil, or_false,
      forall_eq_or_imp, Nat.reduceAdd, forall_eq]
    decide⟩
  obtain ⟨ra, bp, exe, sp, vm, loop, low, engine⟩ := h.step.saved
  have at_ (x y : Word) (eq : 128 + x = y) : base k.old + x = child k.old + y := by
    rw [base, BitVec.add_assoc, eq]
  intro q mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · rw [at_ _ 360 (by decide)]; exact h.step.receiver
  · rw [at_ _ 368 (by decide), at_ _ 400 (by decide)]; exact low
  · rw [at_ _ 376 (by decide)]; exact loop
  · rw [at_ _ 384 (by decide)]; exact engine
  · rw [at_ _ 400 (by decide), at_ _ 424 (by decide)]; exact sp
  · rw [at_ _ 408 (by decide)]; exact exe
  · rw [at_ _ 416 (by decide)]; exact vm
  · rw [at_ _ 424 (by decide)]; exact bp
  · rw [at_ _ 432 (by decide)]; exact ra

/-- The engine and the array of its main stack. -/
theorem _root_.BtcLean.Impl.ISA.X86.Execute.Passed.known (h : Passed p H I k c t)
    (fixed : Holds t.mem k.vm v.fixed) (small : c.pos < 2 ^ 31) :
    Engine p H ⟨base k.old, k.depth, layout.top⟩ I t.mem k.vm k.main
      ((v.at c (readLE t.mem (k.vm + 208) 4)).fields k.main) := by
  refine .of_whole h.world.engine h.world.items h.world.apart ?_ (by simp)
  obtain ⟨idx, cnt, -, alt, tap, cond, minimal⟩ := h.step.context
  obtain ⟨one, two, three⟩ := h.step.header
  have input := h.step.input
  have keep (q : Nat × Nat × Word) (mem : q ∈ v.fixed) := fixed q mem
  simp only [Holds, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  have tok (x y : Word) (eq : 176 + x = y) : k.vm + 176 + x = k.vm + y := by
    rw [BitVec.add_assoc, eq]
  have top (x y : Word) (eq : 288 + x = y) : k.vm + 288 + x = k.vm + y := by
    rw [BitVec.add_assoc, eq]
  refine ⟨keep (0, 4, v.flags) (by simp), keep (8, 8, v.tx 0) (by simp),
    keep (16, 8, v.tx 1) (by simp), keep (24, 8, v.tx 2) (by simp), keep (32, 8, v.tx 3) (by simp),
    keep (40, 8, v.tx 4) (by simp), keep (48, 8, v.tx 5) (by simp), keep (56, 8, v.tx 6) (by simp),
    keep (64, 8, v.tx 7) (by simp), keep (72, 8, v.input) (by simp), keep (88, 8, 0) (by simp),
    keep (80, 2, 0) (by simp), keep (82, 1, 1) (by simp),
    keep (128, 8, v.list) (by simp), cnt, keep (144, 8, v.limit) (by simp), idx, h.step.position,
    keep (168, 8, v.separator) (by simp), input.view.basePtr, ?_, ?_, ?_, rfl, ?_, h.step.err,
    keep (264, 8, v.saved.1) (by simp), keep (272, 8, v.saved.2.1) (by simp),
    keep (280, 8, v.saved.2.2) (by simp), ?_, ?_, ?_,
    minimal, alt, cond, h.step.charged, keep (392, 8, 0) (by simp), tap⟩
  · exact (tok 8 184 (by decide)) ▸ input.view.size
  · exact ((tok 16 192 (by decide)) ▸ input.capacity).trans (by simp [View.at, word])
  · exact place_word ((tok 28 204 (by decide)) ▸ input.view.cursor) (four _ _) small
  · exact (tok 72 248 (by decide)) ▸ input.clear
  · exact (top 0 288 (by decide)) ▸ one
  · exact (top 8 296 (by decide)) ▸ two
  · exact (top 16 304 (by decide)) ▸ three

end BtcLean.Impl.ISA.X86.PayToHash
