import BtcLean.Impl.ISA.LoopVerdict
import BtcLean.Impl.ISA.X86.BoolRun
import BtcLean.Impl.ISA.X86.FinalCheckCode

/-!
  # btcd's CheckErrorCondition on x86-64

  After the last script CheckErrorCondition decides about the main stack. The
  top item must be true. After a witness program it must also be the only item.

  Checked claims:
  * The function returns nil if and only if the stack meets these rules, for
    every stack and every item.
  * Then it leaves the other items on the stack.
-/

namespace BtcLean.Impl.ISA.X86.FinalCheck

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (TopTrue)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode Fills fail_fill)

set_option maxRecDepth 65536

/-- What CheckErrorCondition needs besides the stack. -/
structure CheckCode (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The code of the function. -/
  code : Linked p I start (here, btcdAMD64CheckErrorCondition)
  /-- The code of PopBool. -/
  pop : Linked p I start (btcdAMD64PopBoolBase, btcdAMD64PopBool)
  /-- nipN and the conversion of an error. -/
  stack : StackNeeds p lib H d I start
  /-- The code and the runtime calls for a script error. -/
  error : ErrorCode p lib H d I start

/-- What CheckErrorCondition returns. -/
def Judged (clean : Bool) (stk main : Word) (slots : Nat) (xs : List Item) (t : State) : Prop :=
  (TopTrue clean (xs.map Item.bytes) ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
      Holds t.mem stk main slots xs.tail) ∨
    (¬TopTrue clean (xs.map Item.bytes) ∧ t.regs 0 ≠ 0)

variable {p : Permissions} {lib : Library} {H : GoHeap} {vm main : Word}
  {depth slots d : Nat} {I : Word → Prop} {start : Memory} {xs : List Item} {s : State}
  {clean final : Bool}

/-- CheckErrorCondition decides about the final stack. -/
theorem check_run (enter : GoEnter p H depth 24 here btcdAMD64CheckErrorCondition I start s)
    (needs : CheckCode p lib H d I start) (deep : 232 + d ≤ depth ∧ 296 ≤ depth)
    (r0 : s.regs 0 = vm) (r3 : s.regs 3 = if final then 1 else 0)
    (read : Span p.readable vm 440)
    (known : ∀ heap, GoSpent H (s.regs 4) [(s.regs 4 + word 8, 16)] 0 s.mem heap →
      Behind vm heap ∧ Rules p vm heap final clean)
    (owned : Owned p H ⟨s.regs 4, depth, 24⟩ I (vm + 288) main slots s.mem)
    (holds : Holds s.mem (vm + 288) main slots xs) (seen : ∀ x ∈ xs, x.At p I start)
    (few : xs.length < 2 ^ 31) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Judged clean (vm + 288) main slots xs t ∧
      GoEffect p writerAssert H (s.regs 4) (ranges (vm + 288) main slots ++ [(s.regs 4 + 8, 16)])
        (H.charge 24) s.mem t.mem) s := by
  have user := needs.stack.slices.user
  have code := needs.code
  have canonical := enter.canonical
  have frame := enter.frame
  have base := StackStage.place (L := layout) (d := depth - 48) enter
    (show 48 + (depth - 48) ≤ depth by omega) (by decide) owned holds
  obtain ⟨sp, down, run, b, close⟩ := base
  have some' : 8 ≤ depth - 48 := by omega
  -- An error block ends the function.
  have errors {off next : Nat} {t : State} {ys : List Item}
      (fills : Fills here btcdAMD64CheckErrorCondition layout off next 16)
      (ends : Ends next) (low : (here + word next).toNat < 2 ^ 47)
      (b1 : StackStage p H layout (ranges (vm + 288) main slots) sp (s.regs 14) (depth - 48) I start
        s.mem (vm + 288) main slots [(48, 8, readLE s.mem (s.regs 4) 8)] 0 ys t.mem)
      (run : Runs (here + word off) sp (s.regs 14) t)
      (bad : ¬TopTrue clean (xs.map Item.bytes)) :
      Served p lib (fun t => Back s t ∧ Judged clean (vm + 288) main slots xs t ∧
        GoEffect p writerAssert H (s.regs 4)
          (ranges (vm + 288) main slots ++ [(s.regs 4 + 8, 16)]) (H.charge 24) s.mem t.mem) t := by
    have left := b1.stage.effect.grown.room
    have now := b1.stage.kept
    refine fail_fill needs.error code user fills low (by omega) (by decide) now run (by omega)
      fun u run1 k => ?_
    refine .block (ends code user canonical k run1) fun v ⟨run2, v0, mem⟩ => .done ?_
    have b2 := b1.stage.turn k
    rw [← mem] at b2
    have ⟨back, e⟩ := close (b2.weaken (more := H.charge 24) (by omega)) run2
    exact ⟨back, .inr ⟨bad, by rw [v0]; decide⟩, e⟩
  refine .block (looks (n := xs.length) (clean := clean) b.stage.kept code user run r0 r3 read
    (fun m k => ?_) few) fun t ⟨off, run1, t0, k, which⟩ => ?_
  · have := known m (by
      have := Kept.over (a := ⟨s.regs 4, depth, 24⟩) frame (by rw [down]; exact k) (by
        change 48 ≤ depth; omega)
      exact this)
    have count := (b.turn k).holds.count
    rw [show vm + 288 + 8 = vm + 296 by rw [BitVec.add_assoc]; rfl] at count
    exact ⟨this.1, this.2, count⟩
  have b1 := b.turn k
  rcases which with ⟨rfl, one⟩ | ⟨which, rfl, ne⟩
  swap
  · have bad : ¬TopTrue true (xs.map Item.bytes) := by
      cases xs with
      | nil => exact id
      | cons x rest => exact fun ⟨_, h⟩ => ne (by simpa using h rfl)
    rcases which with rfl | rfl
    · exact errors crowded_old crowded_old_ends (by decide) b1 run1 bad
    · exact errors crowded_tap crowded_tap_ends (by decide) b1 run1 bad
  cases xs with
  | nil =>
    refine .block (empty b1.stage.kept code user run1 t0 read b1.holds.count)
      fun u ⟨run2, same⟩ => ?_
    rw [← same] at b1
    exact errors empty_fills empty_ends (by decide) b1 run2 id
  | cons x rest =>
    refine .block (asks b1.stage.kept code user some' run1 t0 read b1.holds.count few (by simp))
      fun u ⟨m, k, at1, u0⟩ => ?_
    have b2 := b1.turn k
    have hidden := at1.hidden b2.stage.kept.frame some'
    have ⟨owned1, holds1⟩ := b2.object at1 (d := depth - 56) (top := 16) (by omega) (by decide)
    refine (PopBool.bool_run (at1.enter b2.stage.kept.frame needs.pop (d := depth - 56)
      (by omega) (by decide) (by decide)) needs.pop needs.stack (by omega) u0 owned1
      holds1 seen (by
        have := b2.stage.effect.grown.room
        have := hidden.grown.room
        omega)).bind fun t ⟨back, out⟩ => ?_
    have run2 := at1.back back
    have ⟨v0, v3, holds2, e⟩ := out
    have b3 := (b2.visit at1 some' e (of_decide_eq_true rfl) (by decide)).2 holds2
    by_cases value : castToBool x.bytes
    · rw [ite_eq_left value] at v0
      refine Served.block (accepts b3.stage.kept code user canonical run2 v3 (by rw [v0]; rfl))
        fun u ⟨run3, u0, u3, same⟩ => .done ?_
      rw [← same] at b3
      have ⟨back, e⟩ := close (b3.stage.weaken (more := H.charge 24) (Nat.zero_le _)) run3
      exact ⟨back, .inl ⟨⟨value, fun strict => by simpa using one strict⟩, u0, u3, b3.holds⟩, e⟩
    rw [ite_eq_right value] at v0
    refine Served.block (refuses b3.stage.kept code run2 v3 (by rw [v0]; rfl))
      fun u ⟨run3, same⟩ => ?_
    rw [← same] at b3
    exact errors false_fills false_ends (by decide) b3 run3 fun h => value h.1

end BtcLean.Impl.ISA.X86.FinalCheck
