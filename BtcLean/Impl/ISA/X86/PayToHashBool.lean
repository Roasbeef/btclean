import BtcLean.Impl.ISA.X86.PayToHashItem

/-!
  # The pop of a Boolean on x86-64

  The engine pushes true as the byte one and false as the nil slice.

  Checked claims:
  * PopBool removes such an item and returns the Boolean.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Bool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64PopBoolBase

/-- The frame of the routine and its argument slot. -/
abbrev layout : Layout := ⟨24, 8⟩

/-- The item that Script pushes for a Boolean. -/
def item (bit : Bool) : List UInt8 := if bit then [1] else []

variable {p : Permissions} {H : GoHeap} {sp g link vm ptr room main : Word}
  {depth cost n cap : Nat} {I : Word → Prop} {start first : Memory} {s : State} {bit : Bool}

/-- The routine asks for the top item. -/
theorem enter (h : Kept p H layout sp g depth I start first [(24, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64PopBool)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 24) g s) (at_ : s.regs 0 = vm + 288) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first [(24, 8, link)] 0
        m ∧
      Enters btcdAMD64NipNBase (here + 22) sp g m u ∧ u.regs 0 = vm + 288 ∧ u.regs 3 = 0 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 24 16 [(24, 8, link)]
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, at_, rfl⟩

/-- The routine returns the Boolean. -/
theorem leave (h : Kept p H layout sp g depth I start first [(24, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PopBool)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 22) sp g s) (r0 : s.regs 0 = ptr)
    (r3 : s.regs 3 = word (item bit).length) (r7 : s.regs 7 = 0)
    (source : Span p.readable ptr (item bit).length) (stored : Stored ptr (item bit) s.mem) :
    CheckedArrives p s fun u => Runs link (sp + word 32) g u ∧
      (u.regs 0).truncate 8 = (if bit then 1#8 else 0#8) ∧ u.regs 3 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have back : readLE s.mem (sp + 24#64) 8 = link := k.holds (24, 8, link) (.head _)
  refine from_pc run.pc ?_
  go_step text run [r7]
  rw [ite_eq_right (by decide)]
  cases bit with
  | false =>
    change s.regs 3 = 0 at r3
    go_step text run [r3, back]
    go_step text run [r3, back]
    rw [ite_eq_left (by decide)]
    go_step text run [r3, back]
    exact ⟨k.get user 16 8 (by decide), k.get user 24 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩
  | true =>
    change s.regs 3 = 1 at r3
    go_step text run [r3, r0, back]
    go_step text run [r3, r0, back]
    rw [ite_eq_right (by decide)]
    go_step text run [r3, r0, back]
    have place : ptr + BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = ptr := BitVec.add_zero ptr
    have byte : readLE s.mem ptr 1 = 1 := by
      have first : s.mem ptr = 1#8 := by simpa [word, item] using stored 0 (by decide)
      simp [readLE, first]
    rw [place, byte]
    refine ⟨user.read source, ?_⟩
    rw [ite_eq_right (by decide)]
    go_step text run [r3, r0, back]
    rw [ite_eq_right (by decide)]
    go_step text run [r3, r0, back]
    go_step text run [r3, r0, back]
    go_step text run [r3, r0, back]
    exact ⟨k.get user 16 8 (by decide), k.get user 24 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- Every run of PopBool removes the pushed Boolean and returns it. -/
theorem popBool_run (enter' : GoEnter p H depth 16 here btcdAMD64PopBool I start s)
    (code : Linked p I start (here, btcdAMD64PopBool))
    (nip : Linked p I start (btcdAMD64NipNBase, btcdAMD64NipN)) (user : Canonical p)
    (deep : 168 ≤ depth) (at_ : s.regs 0 = vm + 288)
    (items : Items p H ⟨s.regs 4, depth, 16⟩ I s.mem vm main n cap)
    (size : readLE s.mem (vm + 296) 8 = word (n + 1))
    (top : ItemAt p H ⟨s.regs 4, depth, 16⟩ vm s.mem (main + word (24 * n)) ptr room (item bit)) :
    CheckedArrives p s fun t => Back s t ∧ (t.regs 0).truncate 8 = (if bit then 1#8 else 0#8) ∧
      t.regs 3 = 0 ∧ readLE t.mem (vm + 296) 8 = word n ∧
      GoEffect p writerAssert H (s.regs 4) ([(vm + 296, 8)] ++ [(s.regs 4 + 8, 8)]) 0 s.mem
        t.mem := by
  have small := items.small
  have more := items.room
  have held := enter'.frame.held
  have upper : layout.top ≤ 24 + 16 := by decide
  have fits : 24 + 144 ≤ depth := deep
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := 144)
    (rs := [(vm + 296, 8)]) enter' fits (by decide)
  have items : Items p H ⟨sp, 144, layout.top⟩ I s.mem vm main n cap := by
    subst down
    exact items.within (k := 24) enter'.frame fits upper
  have top : ItemAt p H ⟨sp, 144, layout.top⟩ vm s.mem (main + word (24 * n)) ptr
      room (item bit) := by
    subst down
    exact top.callee (k := 24) held fits upper
  refine arrives_bind (enter b.kept code user (by decide) run at_) fun t ⟨m, k, at1, t0, t3⟩ => ?_
  have b := b.turn k
  have ⟨items1, size1⟩ := items.kept k
  refine arrives_bind (pop_item b (.head _) at1 (by decide) nip user (by decide) (by decide) t0 t3
    items1 (j := n) (by omega) (size1.trans size) (top.kept k) (of_decide_eq_true rfl))
    fun t ⟨⟨run, u0, u3, _, u7⟩, b, items, count, still⟩ => ?_
  have top := still _ _ _ _ (top.kept k)
  refine arrives_mono (leave b.kept code user enter'.canonical run u0 u3 u7 top.source.1
    top.stored) fun u ⟨run, answer, nil, same⟩ => ?_
  rw [← same] at b count
  have ⟨back, effect⟩ := close b run
  exact ⟨back, answer, nil, count, effect⟩

end BtcLean.Impl.ISA.X86.PayToHash.Bool
