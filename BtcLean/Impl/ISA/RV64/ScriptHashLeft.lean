import BtcLean.Impl.ISA.RV64.ScriptHashPop

/-!
  # What OP_EQUALVERIFY leaves unchanged on RV64

  abstractVerify has its frame below the wrapper of the opcode, and the
  dispatcher's frame starts 120 bytes higher. The opcode writes its own frames,
  three argument slots of the dispatcher, the stack length and one slot of the
  main stack. Runtime calls may write free memory.

  Checked claims:
  * Every step with these limits keeps the inputs, the objects in use and the
    return address of the dispatcher.
  * A library call leaves the words of the frame outside its argument slots.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The memory `heap` differs from `m` only where the opcode may write. The
frame of abstractVerify starts at `a.sp`. -/
structure Left (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm main : Word) (d cost : Nat) (m heap : Memory) : Prop where
  /-- The inputs and the frame. -/
  frame : GoFrame p H a g I m heap
  /-- The cost of the heap calls. -/
  grown : H.Grown cost m heap
  /-- The return address of the dispatcher. -/
  link : readLE heap (a.sp + word 120) 8 = readLE m (a.sp + word 120) 8
  /-- Other bytes in use. -/
  rest : ∀ x, H.Safe a.sp m x → 352 ≤ (x - (a.sp - word 184)).toNat →
    8 ≤ (x - (vm + 296)).toNat → 24 ≤ (x - StackPush.slot main d).toNat → heap x = m x

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop} {m heap out : Memory}
  {vm main g : Word} {d cost more : Nat}

/-- No step. -/
theorem Left.refl (f : GoFrame p H a g I m m) : Left p H a g I vm main d 0 m m :=
  ⟨f, .refl, rfl, fun _ _ _ _ _ => rfl⟩

/-- A byte outside the area and the two objects. -/
theorem spared_bytes {x : Word} (held : StackArea.Held p H a) (deep : 184 ≤ a.depth)
    (slots : 168 ≤ a.top) (lt : d < 1003) (off : a.Off x) (one : 440 ≤ (x - vm).toNat)
    (two : 24 * 1003 ≤ (x - main).toNat) :
    352 ≤ (x - (a.sp - word 184)).toNat ∧ 8 ≤ (x - (vm + 296)).toNat ∧
      24 ≤ (x - StackPush.slot main d).toNat := by
  refine ⟨held.off_low off deep (by omega), ?_, ?_⟩
  · have := (at_byte one).storeField 296 8 (by decide) 0 Nat.one_pos
    simpa using this
  · have := (at_byte two).storeField (24 * d) 24 (by omega) 0 Nat.one_pos
    simpa [StackPush.slot, word] using this

/-- A runtime call or a step of the opcode. -/
theorem Left.call (h : Left p H a g I vm main d cost m heap) (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (items : GoOwned p H a I main (24 * 1003) m)
    (deep : 184 ≤ a.depth) (slots : 168 ≤ a.top) (lt : d < 1003) (grown : H.Grown more heap out)
    (same : ∀ x, H.Safe a.sp heap x → 352 ≤ (x - (a.sp - word 184)).toNat →
      8 ≤ (x - (vm + 296)).toNat → 24 ≤ (x - StackPush.slot main d).toNat → out x = heap x)
    (link : readLE out (a.sp + word 120) 8 = readLE heap (a.sp + word 120) 8) :
    Left p H a g I vm main d (cost + more) m out where
  frame := { h.frame with
    used := ⟨⟨h.frame.used.area.1, fun i hi => (h.frame.used.area.2 i hi).grown grown⟩,
      fun x low high => grown.live x (h.frame.used.whole x low high)⟩
    same := fun x mem => by
      obtain ⟨one, two, three⟩ := spared_bytes (d := d) f.held deep slots lt (f.off x mem)
        (own.apart x mem) (items.apart x mem)
      exact (same x (h.frame.safe x mem) one two three).trans (h.frame.same x mem)
    safe := fun x mem => (h.frame.safe x mem).grown grown }
  grown := h.grown.trans grown
  link := link.trans h.link
  rest := fun x safe one two three =>
    (same x (safe.grown h.grown) one two three).trans (h.rest x safe one two three)

/-- A step of the opcode without a runtime call. -/
theorem Left.step (h : Left p H a g I vm main d cost m heap) (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (items : GoOwned p H a I main (24 * 1003) m)
    (deep : 184 ≤ a.depth) (slots : 168 ≤ a.top) (lt : d < 1003)
    (same : ∀ x, 352 ≤ (x - (a.sp - word 184)).toNat → 8 ≤ (x - (vm + 296)).toNat →
      24 ≤ (x - StackPush.slot main d).toNat → out x = heap x)
    (link : readLE out (a.sp + word 120) 8 = readLE heap (a.sp + word 120) 8) :
    Left p H a g I vm main d cost m out :=
  h.call f own items deep slots lt (more := 0) (.plain fun x mine => by
    obtain ⟨one, two, three⟩ := spared_bytes (d := d) f.held deep slots lt (f.held.records x mine)
      (own.records mine) (items.records mine)
    exact same x one two three) (fun x _ => same x) link

/-- A byte outside the range of the opcode misses its parts above the frame. -/
theorem off_part {x : Word} {k n : Nat} (fits : k + n ≤ 168)
    (far : 352 ≤ (x - (a.sp - word 184)).toNat) : n ≤ (x - (a.sp + word k)).toNat := by
  have := (at_byte far).storeField (184 + k) n (by omega) 0 Nat.one_pos
  have eq : a.sp - word 184 + BitVec.ofNat 64 (184 + k) = a.sp + word k := by
    rw [BitVec.ofNat_add, word, word]
    grind
  rw [eq] at this
  simpa using this

/-- A library call leaves the words of the frame outside its argument slots. -/
theorem keep_word {start : Memory} {n k : Nat} (f : GoFrame p H a g I start heap)
    (kept : ∀ x, H.Safe a.sp heap x → n ≤ (x - (a.sp + 8)).toNat → out x = heap x)
    (gap : k + 8 ≤ 8 ∨ 8 + n ≤ k) (fits : k + 8 ≤ a.top) (inner : 8 + n ≤ a.top) :
    readLE out (a.sp + word k) 8 = readLE heap (a.sp + word k) 8 := by
  have slot := f.slot (off := k) (k := 8) fits
  exact Taproot.read_kept
    (P := fun x => H.Safe a.sp heap x ∧ n ≤ (x - (a.sp + 8)).toNat) (fun x h => kept x h.1 h.2)
    ⟨slot.1, fun i hi => ⟨slot.2 i hi, f.clear (l := 8) (n := n) (off := k) (k := 8)
      (gap.symm.imp id id) fits inner i hi⟩⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
