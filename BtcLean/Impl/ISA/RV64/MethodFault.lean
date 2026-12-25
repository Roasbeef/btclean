import BtcLean.Impl.ISA.RV64.MethodBox
import BtcLean.Impl.ISA.RV64.MethodNeeds

/-!
  # A stack method that builds its own error on RV64

  DupN, OverN and abstractVerify build a script error in their frame and convert
  it, as nipN does.

  Checked claims:
  * The runtime returns a new script error for an invalid stack operation.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Segwit (Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g ret link ptr size : Word} {depth cost off : Nat} {I : Word → Prop}
  {start first m : Memory} {u : State} {post : State → Prop}

/-- The method built an error at the offset `off` of its frame and calls the
runtime to convert it. -/
theorem Stage.fault
    (b : Stage p H L rs sp g depth I start first
      [(off + 16, 8, size), (off + 8, 8, ptr), (off, 8, word 28), (0, 8, link)] cost m)
    (at_ : Enters btcdRV64ConvTTrampolineBase ret sp g m u) (needs : ErrorNeeds p lib H I start)
    (even : ret &&& ~~~1 = ret) (type : u.regs 10 = btcdRV64ScriptErrorTypeBase)
    (place : u.regs 11 = sp + word off) (inside : 24 ≤ off ∧ off % 8 = 0 ∧ off + 24 ≤ L.frame)
    (room : cost + H.charge 24 ≤ H.room first)
    (next : ∀ t, Runs ret sp g t → StackFault p H btcdRV64ErrorITabBase (t.regs 10) first t.mem →
      Stage p H L rs sp g depth I start first [(0, 8, link)] (cost + H.charge 24) t.mem →
      Served p lib post t) : Served p lib post u := by
  have at_off (j : Nat) : sp + word off + word j = sp + word (off + j) := by
    rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  have top : off + 24 ≤ L.top ∧ 24 ≤ L.top := by unfold Layout.top; omega
  have hold {q : Nat × Nat × Word} (mem : q ∈ [(off + 16, 8, size), (off + 8, 8, ptr),
      (off, 8, word 28), (0, 8, link)]) := b.kept.holds q mem
  have avoid : Avoid [(off + 16, 8, size), (off + 8, 8, ptr), (off, 8, word 28), (0, 8, link)]
      [(8, 16)] L.top := by
    simp only [Avoid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega
  refine b.box needs at_ even type place ⟨top.1, inside.2.1⟩ ⟨hold (.tail _ (.tail _ (.head _))),
      (congrArg (readLE m · 8) (at_off 8)).trans (hold (.tail _ (.head _))),
      (congrArg (readLE m · 8) (at_off 16)).trans (hold (.head _))⟩ room avoid (by omega)
    fun t run k new => next t run ⟨rfl, _, _, new⟩ (k.forget fun q mem => ?_)
  obtain rfl := List.mem_singleton.mp mem
  exact .tail _ (.tail _ (.tail _ (.head _)))

end BtcLean.Impl.ISA.RV64.Method
