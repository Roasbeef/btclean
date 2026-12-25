import BtcLean.Impl.ISA.X86.PayToHashBool
import BtcLean.Impl.ISA.X86.PayToHashCalls
import BtcLean.Impl.ISA.X86.PayToHashCheck
import BtcLean.Impl.ISA.X86.PayToHashImage

/-!
  # The whole CheckErrorCondition method on x86-64

  Checked claim: at the end of a script every run removes the Boolean on top
  of the stack. It returns nil for true and a script error for false.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {main vm ptr room sp : Word}
  {depth d fee n cap k top : Nat} {I J : Word → Prop} {start m : Memory} {s : State}
  {bit final : Bool} {a : StackArea} {g : Word}

/-- The fields of the engine as a callee sees them. -/
theorem Check.Ended.callee (h : Check.Ended p H a m vm n) (held : StackArea.Held p H a)
    (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    Check.Ended p H (a.callee k d top) m vm n :=
  { h with engine := h.engine.callee held deep fits }

/-- Every run at the end of a script removes the Boolean and returns it as an
error or nil. -/
theorem check_run
    (enter : GoEnter p H depth 24 Check.here btcdAMD64CheckErrorCondition I start s)
    (calls : Calls p lib H d fee) (image : Image p I start) (deep : 224 + d ≤ depth)
    (r0 : s.regs 0 = vm) (r3 : s.regs 3 = if final then 1 else 0)
    (ended : Check.Ended p H ⟨s.regs 4, depth, 24⟩ s.mem vm n)
    (items : Items p H ⟨s.regs 4, depth, 24⟩ I s.mem vm main n cap)
    (top : ItemAt p H ⟨s.regs 4, depth, 24⟩ vm s.mem (main + word (24 * n)) ptr room
      (Bool.item bit))
    (heap : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      t.regs 0 = (if bit then 0 else btcdAMD64ErrorITabBase) ∧
      readLE t.mem (vm + 296) 8 = word n ∧
      GoEffect p writerAssert H (s.regs 4) ([(vm + 296, 8)] ++ [(s.regs 4 + 8, 16)])
        (H.charge 24) s.mem t.mem) s := by
  have user := image.user
  have code := image.code _ (show (btcdAMD64CheckErrorConditionBase, btcdAMD64CheckErrorCondition) ∈
    texts by simp [texts])
  have pop := image.code _ (show (btcdAMD64PopBoolBase, btcdAMD64PopBool) ∈ texts by simp [texts])
  have nip := image.code _ (show (btcdAMD64NipNBase, btcdAMD64NipN) ∈ texts by simp [texts])
  have box := image.code _ (show (btcdAMD64ConvTBase, btcdAMD64ConvT) ∈ texts by simp [texts])
  have type := image.data _ (show (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType) ∈
    tables by simp [tables])
  have held := enter.frame.held
  have upper : Check.layout.top ≤ 48 + 24 := by decide
  have fits : 48 + (176 + d) ≤ depth := by omega
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := Check.layout) (d := 176 + d)
    (rs := [(vm + 296, 8)]) enter fits (by decide)
  have items : Items p H ⟨sp, 176 + d, Check.layout.top⟩ I s.mem vm main n cap := by
    subst down
    exact items.within (k := 48) enter.frame fits upper
  have ended : Check.Ended p H ⟨sp, 176 + d, Check.layout.top⟩ s.mem vm n := by
    subst down
    exact ended.callee (k := 48) held fits upper
  have top : ItemAt p H ⟨sp, 176 + d, Check.layout.top⟩ vm s.mem (main + word (24 * n)) ptr
      room (Bool.item bit) := by
    subst down
    exact top.callee (k := 48) held fits upper
  have some' : 8 ≤ 176 + d := by omega
  have inner : 8 + 168 ≤ 176 + d := by omega
  refine .block (Check.enter b.kept code user run r0 r3 ended) fun t ⟨run, t0, k⟩ => ?_
  have b := b.turn k
  refine .block (Check.ask b.kept code user some' run t0 (ended.kept k))
    fun t ⟨m, k', at1, t0⟩ => ?_
  have b := b.turn k'
  have ⟨items1, size1⟩ := items.kept k
  have ⟨items1, size1'⟩ := items1.kept k'
  have ⟨items2, size2⟩ := items_enter (d := 168) (top := 16) items1 b.kept at1 inner (by decide)
  refine .block (Bool.popBool_run (bit := bit) (at1.enter b.kept.frame pop inner (by decide)
    (by decide)) pop nip user (by decide) t0 items2
    (size2.trans (size1'.trans (size1.trans ended.count)))
    (((top.kept k).kept k').enter b.kept at1 inner (by decide)))
    fun t ⟨back, answer, nil, count, effect⟩ => ?_
  have ⟨e, b⟩ := b.visit (qs := [(vm + 296, 8)]) at1 some' effect (fun q mem => mem)
    (fun q mem => by obtain rfl := List.mem_singleton.mp mem; exact items1.count)
    (of_decide_eq_true rfl) (by decide)
  have run := at1.back back
  cases bit with
  | true =>
    refine .block (Check.yes b.kept code user enter.canonical run nil answer)
      fun u ⟨run, u0, same⟩ => ?_
    rw [← same] at b count
    have ⟨back, effect⟩ := close (b.weaken (Nat.zero_le (H.charge 24))) run
    exact .done ⟨back, u0, count, effect⟩
  | false =>
    refine .block (Check.no b.kept code user some' run nil answer)
      fun u ⟨m1, k1, at2, u0, u3⟩ => ?_
    have error : Spend.ErrorAt m1 (sp + word 16) 10 (Check.here + 3455611#64) 44 :=
      ⟨known% k1 16 8 (10), by rw [BitVec.add_assoc]; exact known% k1 24 8
        (Check.here + 3455611#64), by rw [BitVec.add_assoc]; exact known% k1 32 8 (44)⟩
    have left := b.effect.grown.room
    refine k1.box calls.boxes at2 box (by omega) (by decide) type u0 u3 (by decide) (by decide)
      error (by omega) (of_decide_eq_true rfl)
      (by decide) fun x run k3 _ => ?_
    refine .block (Check.fail k3 (by field_mem) code user enter.canonical run)
      fun y ⟨run, y0, same⟩ => ?_
    have count := (k3.word (.owned (items1.count.after e.grown))).trans count
    have b := b.turn k3
    rw [← same] at b count
    have ⟨back, effect⟩ := close (b.weaken (more := H.charge 24) (by omega)) run
    exact .done ⟨back, y0, count, effect⟩

end BtcLean.Impl.ISA.X86.PayToHash
