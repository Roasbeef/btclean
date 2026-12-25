import BtcLean.Impl.ISA.GoSpent
import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.GoStage
import BtcLean.Impl.ISA.X86.MultisigEnv

/-!
  # btcd's opcodeCheckMultiSig between two of its steps on x86-64

  Between two steps the opcode knows its inputs, some words of its frame, the
  depth of the main stack and the number of operations. The return address
  lies at the offset 592 of the frame.

  Two buffers at the offsets from 504 to 560 of the frame hold short tables.
  Most blocks do not store to them. The proofs of these blocks list the seven
  words of the buffers among the known words, so the tables survive.

  Checked claims:
  * Blocks and calls that change only the frame keep these facts.
  * A block that keeps the seven words does not change the buffers.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The linked address of the opcode. -/
abbrev here : Word := btcdAMD64OpCheckMultiSigBase

/-- The frame of the opcode and its argument slots. -/
abbrev layout : Layout := ⟨592, 40⟩

/-- The two words of the engine that the opcode writes. -/
def gaps (vm : Word) : List (Word × Nat) := [(vm + 296, 8), (vm + 376, 8)]

/-- The facts between two steps. The memory `first` is the one at the entry.
The main stack has `d` items, the frame holds the words of the list, and at
most `cost` was taken from the heap. -/
structure Paused (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (start first : Memory) (d ops cost : Nat) (l : Fields) (m : Memory) : Prop where
  /-- The frame, its words and the changes since the entry. -/
  stage : Stage p H layout (gaps c.vm) sp c.thread depth I start first l cost m
  /-- The opcode may write the two words of the engine. -/
  lent : ∀ q ∈ gaps c.vm, GoOwned p H ⟨sp, depth, layout.top⟩ I q.1 q.2 m
  /-- The depth of the main stack. -/
  items : readLE m (c.vm + 296) 8 = word d
  /-- The number of operations. -/
  count : readLE m (c.vm + 376) 8 = word ops

/-- The seven words of the two buffers. -/
abbrev buffers (w : Nat → Word) : Fields :=
  [(504, 8, w 0), (512, 8, w 1), (520, 8, w 2), (528, 8, w 3), (536, 8, w 4), (544, 8, w 5),
    (552, 8, w 6)]

/-- The words of the two buffers in the memory `m`. -/
def saved (m : Memory) (sp : Word) (i : Nat) : Word := readLE m (sp + word (504 + 8 * i)) 8

/-- `spare% w [l]` lists the known words `l` of the frame and then the words
`w` of the two buffers. -/
macro "spare% " w:term:max " [" l:term,* "]" : term =>
  `([$l,*, (504, 8, $w 0), (512, 8, $w 1), (520, 8, $w 2), (528, 8, $w 3), (536, 8, $w 4),
    (544, 8, $w 5), (552, 8, $w 6)])

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp g : Word} {depth : Nat} {c : Call}
  {cur : Cursor} {index d ops cost more n : Nat} {flags : Script.Flags} {script : List UInt8}
  {start first m heap : Memory} {l l' : Fields} {w : Nat → Word}

/-- The next number. -/
theorem word_succ (n : Nat) : word n + 1 = word (n + 1) := by
  rw [word, word, BitVec.ofNat_add]
  rfl

/-- A small number as a word. -/
theorem word_nat (small : n < 2 ^ 64) : (word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- A block that keeps the words of the buffers from the offset `lo` changes
only the rest of the frame. -/
theorem kept_spent (k : Kept p H layout sp g depth I start m l more heap) {i : Nat}
    (has : ∀ j, i ≤ j → j < 7 → (504 + 8 * j, 8, saved m sp j) ∈ l) (le : i ≤ 7) :
    GoSpent H sp [(sp + word 0, 504 + 8 * i), (sp + word 560, 80)] more m heap := by
  refine ⟨k.effect.grown, fun x safe off => ?_⟩
  have low := off _ (.head _)
  have high := off _ (.tail _ (.head _))
  dsimp only at low high
  rw [show sp + word 0 = sp from BitVec.add_zero sp] at low
  have dist (n : Nat) (small : n < 2 ^ 64) :
      (x - (sp + word n)).toNat = (2 ^ 64 - n + (x - sp).toNat) % 2 ^ 64 := by
    rw [← BitVec.sub_sub, BitVec.toNat_sub, word_nat small]
  rw [dist 560 (by decide)] at high
  have bound := (x - sp).isLt
  by_cases inner : (x - sp).toNat < 560
  · obtain ⟨j, b, eq, lt⟩ : ∃ j b, (x - sp).toNat = 504 + 8 * j + b ∧ b < 8 :=
      ⟨((x - sp).toNat - 504) / 8, ((x - sp).toNat - 504) % 8, by omega, by omega⟩
    have at_ : x = sp + word (504 + 8 * j) + word b := by
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, ← eq, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have same : readLE heap (sp + word (504 + 8 * j)) 8 = readLE m (sp + word (504 + 8 * j)) 8 :=
      k.holds _ (has j (by omega) (by omega))
    rw [at_, ← readLE_byte heap _ (le_refl 8) lt, same, readLE_byte m _ (le_refl 8) lt]
  refine k.effect.kept x safe fun r mem => ?_
  simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · dsimp only
    omega
  dsimp only
  rw [dist _ (by decide)]
  omega

namespace Paused

/-- The two words of the engine are not among the changes of a block. -/
private theorem still (h : Paused p H I sp depth c start first d ops cost l m)
    (k : Kept p H layout sp c.thread depth I start m l' more heap) {q : Word × Nat}
    (mem : q ∈ gaps c.vm) : readLE heap q.1 q.2 = readLE m q.1 q.2 :=
  k.word (.owned (h.lent q mem))

/-- Steps that change only the frame. -/
theorem turn (h : Paused p H I sp depth c start first d ops cost l m)
    (k : Kept p H layout sp c.thread depth I start m l' more heap) :
    Paused p H I sp depth c start first d ops (cost + more) l' heap where
  stage := h.stage.turn k
  lent q mem := (h.lent q mem).after k.effect.grown
  items := (h.still k (.head _)).trans h.items
  count := (h.still k (.tail _ (.head _))).trans h.count

/-- A block starts with the words of the buffers. If it still has them at its
end, it did not change the buffers. -/
theorem begin (h : Paused p H I sp depth c start first d ops cost l m) :
    Kept p H layout sp c.thread depth I start m (l ++ buffers (saved m sp)) 0 m where
  frame := h.stage.kept.frame
  effect := .refl
  holds q mem := by
    rcases List.mem_append.mp mem with mem | mem
    · exact h.stage.kept.holds q mem
    simp only [buffers, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  inside q mem := by
    rcases List.mem_append.mp mem with mem | mem
    · exact h.stage.kept.inside q mem
    simp only [buffers, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl

/-- The end of such a block. -/
theorem finish (h : Paused p H I sp depth c start first d ops cost l m)
    (k : Kept p H layout sp c.thread depth I start m (l' ++ buffers (saved m sp)) more heap) :
    Paused p H I sp depth c start first d ops (cost + more) l' heap ∧
      GoSpent H sp [(sp + word 0, 504), (sp + word 560, 80)] more m heap := by
  refine ⟨h.turn (k.forget fun q mem => List.mem_append_left _ mem),
    kept_spent (i := 0) k (fun j _ lt => List.mem_append_right _ ?_) (by decide)⟩
  interval_cases j <;> simp [buffers]

/-- Some known words are no longer needed. -/
theorem forget (h : Paused p H I sp depth c start first d ops cost l m) (sub : ∀ q ∈ l', q ∈ l) :
    Paused p H I sp depth c start first d ops cost l' m :=
  { h with stage := h.stage.forget sub }

/-- A higher bound on the heap use. -/
theorem weaken (h : Paused p H I sp depth c start first d ops cost l m) (le : cost ≤ more) :
    Paused p H I sp depth c start first d ops more l m :=
  { h with stage := h.stage.weaken le }

/-- The frame. -/
theorem frame (h : Paused p H I sp depth c start first d ops cost l m) :
    GoFrame p H ⟨sp, depth, layout.top⟩ c.thread I start m := h.stage.kept.frame

/-- What the opcode has taken from the heap. -/
theorem grown (h : Paused p H I sp depth c start first d ops cost l m) :
    H.Grown cost first m := h.stage.effect.grown

/-- The engine lies outside the stack area, and a runtime call leaves it
alone. -/
theorem engine (h : Paused p H I sp depth c start first d ops cost l m)
    (env : Env p I c cur index flags script start) :
    Span (fun x => H.Safe sp m x ∧ StackArea.Off ⟨sp, depth, layout.top⟩ x) c.vm 440 := by
  have both {off n : Nat} (span : Span I (c.vm + BitVec.ofNat 64 off) n) {i : Nat}
      (low : off ≤ i) (high : i < off + n) : H.Safe sp m (c.vm + BitVec.ofNat 64 i) ∧
        StackArea.Off ⟨sp, depth, layout.top⟩ (c.vm + BitVec.ofNat 64 i) := by
    have one := span.2 (i - off) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' low] at one
    exact ⟨h.frame.safe _ one, h.frame.off _ one⟩
  have mine {off : Nat} (mem : (c.vm + BitVec.ofNat 64 off, 8) ∈ gaps c.vm) {i : Nat}
      (low : off ≤ i) (high : i < off + 8) : H.Safe sp m (c.vm + BitVec.ofNat 64 i) ∧
        StackArea.Off ⟨sp, depth, layout.top⟩ (c.vm + BitVec.ofNat 64 i) := by
    have own := h.lent _ mem
    have one := own.safe.2 (i - off) (by dsimp only; omega)
    have two := own.off.2 (i - off) (by dsimp only; omega)
    dsimp only at one two
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' low] at one two
    exact ⟨one, two⟩
  refine ⟨env.engine.1, fun i hi => ?_⟩
  by_cases a : i < 296
  · exact both (off := 0) (by simpa using env.fixed.1) (Nat.zero_le _) (by omega)
  by_cases b : i < 304
  · exact mine (off := 296) (.head _) (by omega) (by omega)
  by_cases d : i < 376
  · exact both (off := 304) env.fixed.2.1 (by omega) (by omega)
  by_cases e : i < 384
  · exact mine (off := 376) (.tail _ (.head _)) (by omega) (by omega)
  exact both (off := 384) env.fixed.2.2 (by omega) (by omega)

end Paused

end BtcLean.Impl.ISA.X86.Multisig
