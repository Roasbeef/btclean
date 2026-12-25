import BtcLean.Impl.ISA.RV64.FinalCheck
import BtcLean.Impl.ISA.RV64.KeyPathEnd

/-!
  # CheckErrorCondition after a Taproot mark on RV64

  verifyWitnessProgram marks a spend by the key path as a success. It also marks a script
  path that succeeds without a run of the script.

  Checked claims:
  * With this mark the function returns nil, whatever is on the stack.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (markedCheck returned)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {G : Ground} {lib : Library} {out : State → Prop} {s : State} {d : Nat}

/-- The engine at `vm` has Taproot data with the mark. -/
def Marked (p : Permissions) (vm : Word) (m : Memory) : Prop :=
  ∃ o, readLE m (vm + 424) 8 = o ∧ Span p.readable o 72 ∧ o ≠ 0 ∧ readLE m (o + 64) 1 = 1

open FinalCheck BoolPop in
/-- CheckErrorCondition accepts a marked spend. -/
theorem checkMarked (code : CheckCode G lib)
    (c : Calls G d btcdRV64CheckErrorConditionBase s) (deep : 208 ≤ d)
    (self : s.regs 10 = G.vm)
    (mark : ∀ heap, GoSpent G.H (s.regs 2) [] 0 s.mem heap → Marked G.p G.vm heap)
    (k : ∀ t, Back s t → GoSpent G.H (s.regs 2) [] 0 s.mem t.mem → t.regs 10 = 0 →
      Served G.p lib out t) :
    Served G.p lib out s := by
  obtain ⟨_, r, m⟩ := s
  obtain ⟨pc, even, thread, e⟩ := c
  dsimp only at pc even thread e self mark k
  subst pc
  obtain ⟨f, eq⟩ : ∃ f, r 2 = f + word 48 := ⟨r 2 - word 48, (BitVec.sub_add_cancel _ _).symm⟩
  rw [eq] at e mark
  obtain ⟨read, write, align⟩ := e.under (by omega) rfl
  obtain ⟨guard, bound⟩ := e.guard (by dsimp only; omega)
  have write' : Span G.p.writable f 48 := by simpa using write.field 0 48 (by decide)
  have read' : Span G.p.readable f 48 := by simpa using read.field 0 48 (by decide)
  refine .block (opened (code.text.now e.frame) code.text.1 eq (by rw [thread]; exact guard)
    (by rw [thread]; exact bound) write' align)
    fun ⟨_, r0, m0⟩ ⟨pc0, sp0, g0, self0, last0, mem0⟩ => ?_
  dsimp only at pc0 sp0 g0 self0 last0 mem0
  subst pc0
  have b0 : Body G f 160 48 0 [] m 0 [(0, r 1)] m0 := by
    rw [mem0]
    exact Body.enter (st := [(0, 8, r 1), (0, 8, r 1)]) e (by decide) (by omega) rfl (by simp) rfl
      rfl
  have spent := spent_drop b0.spent le_rfl
  obtain ⟨o, held, object, some_, one⟩ := mark m0 spent
  have back := b0.words.get (off := 0) rfl
  rw [show f + word 0 = f from BitVec.add_zero _] at back
  refine .block (returned (markedCheck (code.text.now b0.stage.frame) code.text.1 read' align e.read
    e.lined.1 object some_ sp0 (self0.trans self) held one back even))
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, mem1, nil⟩ => ?_
  dsimp only at pc1 sp1 g1 mem1 nil
  subst mem1
  exact k _ ⟨pc1, sp1.trans eq.symm, g1.trans g0⟩ (by rw [eq]; exact spent) nil

end BtcLean.Impl.ISA.RV64
