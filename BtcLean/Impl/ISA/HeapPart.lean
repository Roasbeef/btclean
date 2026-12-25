import BtcLean.Impl.ISA.HeapNest

/-!
  # A call that uses only a part of the stack

  A callee may take a part of its caller's stack as its whole stack. The
  rest of the caller's frame is then ordinary memory that it can read.

  Checked claims:
  * `HeapWork.part`: such a callee starts without blocks of its own.
  * `HeapWork.within`: its work is part of the caller's work.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {H : Heap ok} {S T : Word × Nat} {base m heap : Memory}
  {mine : List (Word × Nat)} {k j : Nat}

/-- The callee starts with a part of the stack. -/
theorem HeapWork.part (h : HeapWork H S base m mine k) (part : Part T S) :
    HeapWork H T m m [] k :=
  .start (h.owned ⟨S, List.mem_cons_self, part⟩) h.room

/-- When it has released its blocks, the caller goes on. -/
theorem HeapWork.within (h : HeapWork H S base m mine k) (g : HeapWork H T m heap [] j)
    (part : Part T S) : HeapWork H S base heap mine j := by
  have wide : H.Keeps [S] m heap := g.keeps.parts
    (List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, part⟩)
  refine ⟨fun i lt => ?_, h.keeps.trans wide, fun b mem => ?_, h.fresh, h.away, h.apart,
    h.usable, g.room, fun b n pos old => g.older b n pos (h.older b n pos old)⟩
  · by_cases hit : Hits T (S.1 + BitVec.ofNat 64 i)
    · exact g.stack.hit hit
    · exact (g.keeps _ (h.stack i lt) (outside_iff.mpr
        (List.forall_mem_singleton.mpr hit))).2
  · exact g.older b.1 b.2 (h.usable b mem).2 (h.live b mem)

end BtcLean.Impl.ISA
