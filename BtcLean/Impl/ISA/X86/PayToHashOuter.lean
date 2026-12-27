import BtcLean.Impl.ISA.GoFrameRaise
import BtcLean.Impl.ISA.X86.PayToHashFar
import BtcLean.Impl.ISA.X86.PayToHashTail

/-!
  # Step returns to the loop on x86-64

  When Step has returned, the frame base is the one of the loop. The frame of
  Step is free then, and the last check may use it.

  Checked claims:
  * The facts about the frame, the engine and its fields hold for the higher
    base.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {a : StackArea} {sp g vm main o b bp ra : Word}
  {depth n k : Nat} {I : Word → Prop} {start m : Memory} {E : Fields}

/-- A higher frame base with the inputs of an earlier memory. -/
theorem raise_frame (f : GoFrame p H a g I start m) (fits : k < a.top) (even : k % 8 = 0) :
    GoFrame p H ⟨a.sp + word k, a.depth + k, a.top - k⟩ g I start m := by
  have now : GoFrame p H a g I m m :=
    { f with
      bound := by rw [f.read f.guard.2.2]; exact f.bound
      mark := by rw [f.read f.guard.2.2]; exact f.mark
      same := fun _ _ => rfl }
  have high := now.upward fits even
  exact { high with
    bound := by rw [← f.read f.guard.2.2]; exact high.bound
    mark := by rw [← f.read f.guard.2.2]; exact high.mark
    same := f.same }

/-- A slice as it looks from the higher base. -/
theorem raise_source (f : GoFrame p H a g I start m) (fits : k < a.top)
    (h : Source p H a m b n) : Source p H ⟨a.sp + word k, a.depth + k, a.top - k⟩ m b n := by
  have now : GoFrame p H a g I m m :=
    { f with
      bound := by rw [f.read f.guard.2.2]; exact f.bound
      mark := by rw [f.read f.guard.2.2]; exact f.mark
      same := fun _ _ => rfl }
  exact ⟨h.1, ⟨h.2.1.1, fun i hi => now.raise_safe fits (h.2.1.2 i hi) (h.2.2.2 i hi)⟩,
    ⟨h.2.2.1, fun i hi => (now.raise_off fits).mpr (h.2.2.2 i hi)⟩⟩

/-- An object as it looks from the higher base. -/
theorem raise_owned (f : GoFrame p H a g I start m) (fits : k < a.top)
    (h : GoOwned p H a I o n m) : GoOwned p H ⟨a.sp + word k, a.depth + k, a.top - k⟩ I o n m :=
  have source := raise_source f fits (.owned h)
  { h with
    safe := source.2.1
    off := source.2.2 }

namespace Tail

/-- The frames of the loop and Execute. -/
abbrev outer : Layout := ⟨48, 88⟩

/-- The words that the loop and Execute saved. -/
abbrev saves (sp vm bp ra : Word) : Fields :=
  [(16, 8, sp + word 40), (24, 8, btcdAMD64ExecuteBase + 48), (32, 8, vm), (40, 8, bp),
    (48, 8, ra)]

/-- The loop has its frame again. -/
theorem rise (h : Kept p H layout sp g depth I start m (links sp vm bp ra) 0 m) :
    Kept p H outer (sp + word 256) g (depth + 256) I start m (saves (sp + word 256) vm bp ra) 0
      m where
  frame := raise_frame h.frame (k := 256) (show 256 < layout.top by decide) (by decide)
  effect := .refl
  holds q mem := by
    have at_ (off : Nat) : sp + word 256 + word off = sp + word (256 + off) := by
      rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> rw [at_]
    · exact (known% h 272 8 (sp + word 296)).trans (at_ 40).symm
    · exact known% h 280 8 (btcdAMD64ExecuteBase + 48)
    · exact known% h 288 8 (vm)
    · exact known% h 296 8 (bp)
    exact known% h 304 8 (ra)
  inside q mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

/-- The engine as the loop sees it. -/
theorem rise_engine (e : Engine p H ⟨sp, depth, layout.top⟩ I m vm main E)
    (h : GoFrame p H ⟨sp, depth, layout.top⟩ g I start m) :
    Engine p H ⟨sp + word 256, depth + 256, outer.top⟩ I m vm main E :=
  { e with
    whole := raise_source h (k := 256) (show 256 < layout.top by decide) e.whole
    own := fun r mem => raise_owned h (k := 256) (show 256 < layout.top by decide) (e.own r mem)
    table := raise_owned h (k := 256) (show 256 < layout.top by decide) e.table }

end Tail

end BtcLean.Impl.ISA.X86.PayToHash
