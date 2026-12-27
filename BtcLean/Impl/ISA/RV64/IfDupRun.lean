import BtcLean.Impl.ISA.LoopIfDup
import BtcLean.Impl.ISA.RV64.IfDupBlocks
import BtcLean.Impl.ISA.RV64.LoopLeaf
import BtcLean.Impl.ISA.RV64.MethodEntry
import BtcLean.Impl.ISA.RV64.MethodFault

/-!
  # OP_IFDUP in btcd on RV64

  Checked claim: btcd's function for OP_IFDUP does what the rule of the opcode
  says. It pushes a copy of the top item if a byte of the item is not zero, and
  a sign bit in the last byte does not count. It returns an error for an empty
  stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Method
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)

variable {j : Job} {lib : Library} {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)}
  {sp g vm link : Word} {depth cost i : Nat} {I : Word → Prop} {start first : Memory}
  {x : Item} {bytes : List UInt8} {s : State}

/-- The scan of the bytes of the item from the index `i`. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Method.IfDup.scan
    (k : Stage p H IfDup.layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (IfDup.here, btcdRV64OpIfDup))
    (run : Method.Runs (IfDup.here + 176) sp g s)
    (r : IfDup.Loaded vm x s.regs) (index : s.regs 9 = word i) (small : x.bytes.length < 2 ^ 63)
    (more : i + bytes.length = x.bytes.length) (read : Span p.readable x.ptr x.bytes.length)
    (view : ∀ k (h : k < bytes.length), s.mem (x.ptr + word (i + k)) = bytes[k].toBitVec) :
    Served p lib (fun u => Method.Runs (IfDup.here + if castToBool bytes then 208 else 350) sp g u ∧
      u.mem = s.mem ∧ (castToBool bytes → IfDup.Loaded vm x u.regs)) s := by
  induction bytes generalizing i s with
  | nil =>
    obtain rfl : i = x.bytes.length := by simpa using more
    exact .block (IfDup.stops k code run r index) fun u h => .done ⟨h.1, h.2, nofun⟩
  | cons b' bytes ih =>
    refine .block (IfDup.looks k code run r index small more read (view 0 (by simp)))
      fun u ⟨same, r, way⟩ => ?_
    rcases way with ⟨rfl, run, r9⟩ | ⟨-, run⟩
    · rw [Script.castToBool_zero_cons, ← same]
      refine ih (by rw [same]; exact k) run r r9 (by simp at more; omega) fun k h => ?_
      rw [same, show i + 1 + k = i + (k + 1) by omega]
      exact view (k + 1) (by simpa using h)
    exact .done ⟨run, same, fun _ => r⟩

/-- btcd's OP_IFDUP. -/
theorem if_dup_runs (deep : 128 ≤ j.need) (fee : j.H.charge 24 ≤ j.fee)
    (code : ∀ (v : Visit) m, j.extra v.I m →
      Linked j.p v.I m (btcdRV64OpIfDupBase, btcdRV64OpIfDup))
    (needs : ∀ (v : Visit) m, j.extra v.I m → StackNeeds j.p lib j.H v.I m) :
    Runs j lib btcdRV64OpIfDupBase opcodeArgs 115 := by
  refine StackRuns.runs (rule := ifDupRule) ?_ (if_dup_rule _)
  intro v s op e
  have g := e.given
  have text := code v _ g.extra
  have needs := needs v _ g.extra
  obtain ⟨items, o⟩ := e.opened (n := 40) text (by decide)
  have room := o.room
  have few := o.few
  have one : adds v.op = 1 := by rw [op]; rfl
  suffices Served j.p lib (fun t => Back s t ∧ Shuffled j.H (s.regs 2) j.pl.vm j.pl.main j.pl.rows
      40 (j.H.charge 24) s.mem (t.regs 10) t.mem (ifDuped items)) s by
    refine this.mono fun t ⟨back, out⟩ => ⟨back, ?_⟩
    rw [e.stack] at out
    refine g.moved o.stack ?_ (fun ys => if_duped_mem) le_rfl fee out
    rw [o.bytes]
    exact if_duped_rule _ _
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := IfDup.layout) (d := j.need - 128)
    o.enter (show 128 + (j.need - 128) ≤ j.need by omega) (by decide) o.owned o.holds
  cases items with
  | nil =>
    refine .block (IfDup.complains b text run rfl e.args.2.2.2.2)
      fun u ⟨m, ptr, k, at_, r10, r11⟩ => ?_
    refine (b.stage.turn k).fault at_ needs.errors (by decide) r10 r11 (by decide) (by omega)
      fun t run fault last => ?_
    refine .block (IfDup.refuses last text o.enter.even run)
      fun v ⟨run, same, r10⟩ => .done ?_
    rw [← same] at last
    have ⟨back, spent⟩ := close last run
    refine ⟨back, by simpa using spent, ?_⟩
    rw [r10]
    exact (by decide : TokenizerImages.btcdRV64ErrorITabBase ≠ 0)
  | cons x rest =>
    refine .block (IfDup.reads b text run rfl e.args.2.2.2.2) fun u ⟨k, run, r, r9⟩ => ?_
    have next := (b.turn k).forget (l' := [(0, 8, _)]) fun q mem => List.mem_cons_of_mem _ mem
    have ⟨read, view, _⟩ := item_kept (heap := u.mem) (J := v.I) (o.stack.2.2.2 x (.head _))
      fun x mine => ⟨mine, k.frame.same x mine⟩
    have short := (o.stack.2.2.2 x (.head _)).2.2.1
    refine (IfDup.scan next.stage text run r r9 (by omega) (Nat.zero_add _)
      (read.mono fun _ h => h.1) fun k h => by simpa using view k h).bind
      fun u ⟨run, same, r⟩ => ?_
    rw [← same] at next
    by_cases value : castToBool x.bytes
    · rw [ite_eq_left value] at run
      refine Served.block (IfDup.pushes next text needs.slices.quiet o.enter.even run (r value)
        (by omega)) fun v ⟨run, r10, last⟩ => .done ?_
      have ⟨back, spent⟩ := close last.stage run
      refine ⟨back, spent.wider (fun _ mem => mem) (Nat.zero_le _), ?_⟩
      rw [ifDuped, ite_eq_left value]
      exact ⟨r10, last.holds⟩
    rw [ite_eq_right value] at run
    refine Served.block (IfDup.ends next.stage text o.enter.even run)
      fun v ⟨run, same, r10⟩ => .done ?_
    rw [← same] at next
    have ⟨back, spent⟩ := close next.stage run
    refine ⟨back, spent.wider (fun _ mem => mem) (Nat.zero_le _), ?_⟩
    rw [ifDuped, ite_eq_right value]
    exact ⟨r10, next.holds⟩

end BtcLean.Impl.ISA.RV64.Loop
