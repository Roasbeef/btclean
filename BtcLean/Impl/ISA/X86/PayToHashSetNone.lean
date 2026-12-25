import BtcLean.Impl.ISA.X86.LoopClear
import BtcLean.Impl.ISA.X86.PayToHashSetRun

/-!
  # setStack on a stack of any depth on x86-64

  setStack removes all items with DropN and then appends the new ones. On an
  empty stack DropN returns an error, and setStack ignores it.

  Checked claim: every run copies the headers of the given array to the table of
  the stack, also if the stack was empty.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (drop_none)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {main vm src : Word}
  {depth d n cap size : Nat} {I : Word → Prop} {start : Memory} {s : State}

/-- Every run on an empty stack appends the items of the array. -/
theorem set_none (enter : GoEnter p H depth 40 Set.here btcdAMD64SetStack I start s)
    (code : Linked p I start (Set.here, btcdAMD64SetStack))
    (drop : Linked p I start (Drop.here, btcdAMD64DropN)) (needs : StackNeeds p lib H d I start)
    (tables : Opcodes p I start) (deep : 176 + d ≤ depth) (r0 : s.regs 0 = vm + 288)
    (r3 : s.regs 3 = src) (r1 : s.regs 1 = word n)
    (h : Refill p H ⟨s.regs 4, depth, 40⟩ I s.mem vm main src n cap size)
    (count : readLE s.mem (vm + 296) 8 = 0) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ readLE t.mem (vm + 296) 8 = word n ∧
      (∀ x, x < n → Copied t.mem s.mem main src x) ∧
      GoEffect p writerAssert H (s.regs 4) (setWrites vm main size ++ [(s.regs 4 + 8, 32)])
        (H.charge 24) s.mem t.mem) s := by
  have user := needs.slices.user
  have held := enter.frame.held
  have top : Set.layout.top ≤ 104 + 40 := by decide
  have fits : 104 + (72 + d) ≤ depth := by omega
  have low : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := Set.layout) (d := 72 + d)
    (rs := setWrites vm main size) enter fits (by decide)
  have h : Refill p H ⟨sp, 72 + d, Set.layout.top⟩ I s.mem vm main src n cap size := by
    subst down
    exact { h with
      items := h.items.within (k := 104) enter.frame fits top
      table := h.table.callee (k := 104) enter.frame fits top
      source := h.source.callee (k := 104) held fits top }
  refine .block (Set.enter b.kept code user (by omega) run r0 r3 r1
    (low ▸ .owned h.items.count)) fun t ⟨m, k, at_, t0, t3⟩ => ?_
  rw [low, count] at t3
  have b := b.turn k
  have ⟨now, _⟩ := h.kept b
  have inner : 8 + (64 + d) ≤ 72 + d := by omega
  have tall : 24 ≤ 8 + Set.layout.top := by decide
  have hidden := at_.hidden b.kept.frame (by omega)
  have left := b.effect.grown.room
  have more := hidden.grown.room
  refine (drop_none (at_.enter b.kept.frame drop inner tall (by decide)) drop needs le_rfl t3
    (by omega)).bind fun u ⟨back, effect⟩ => ?_
  change Served p lib _ u
  have k2 := b.kept.called at_ (by omega) effect (of_decide_eq_true rfl) (by decide)
  have count2 : readLE u.mem (vm + 296) 8 = word 0 :=
    (k2.word (.owned now.items.count)).trans ((k.word (.owned h.items.count)).trans count)
  have b := b.turn k2
  refine .block (Set.begin b.kept code user (at_.back back))
    fun v ⟨run, ⟨v0, v1, v2, v6⟩, same⟩ => ?_
  rw [← same] at b count2
  refine .block (set_loop code user tables enter.canonical h (by field_mem) n 0 v
    (Nat.zero_add n) (b.weaken (more := H.charge 24) (by omega)) run v0 v1 v2 v6 count2
    fun x lt => absurd lt (Nat.not_lt_zero x)) fun w ⟨run, b, count, copies⟩ => ?_
  have ⟨back, effect⟩ := close b run
  exact .done ⟨back, count, copies, effect⟩

/-- Every run replaces the items of the stack by those of the array. -/
theorem set_all {old : Nat} (enter : GoEnter p H depth 40 Set.here btcdAMD64SetStack I start s)
    (code : Linked p I start (Set.here, btcdAMD64SetStack))
    (drop : Linked p I start (Drop.here, btcdAMD64DropN)) (needs : StackNeeds p lib H d I start)
    (tables : Opcodes p I start) (deep : 312 ≤ depth ∧ 176 + d ≤ depth)
    (r0 : s.regs 0 = vm + 288) (r3 : s.regs 3 = src) (r1 : s.regs 1 = word n)
    (h : Refill p H ⟨s.regs 4, depth, 40⟩ I s.mem vm main src n cap size)
    (count : readLE s.mem (vm + 296) 8 = word old) (full : 24 * old ≤ size) (small : old < 2 ^ 31)
    (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ readLE t.mem (vm + 296) 8 = word n ∧
      (∀ x, x < n → Copied t.mem s.mem main src x) ∧
      GoEffect p writerAssert H (s.regs 4) (setWrites vm main size ++ [(s.regs 4 + 8, 32)])
        (H.charge 24) s.mem t.mem) s := by
  cases old with
  | zero => exact set_none enter code drop needs tables deep.2 r0 r3 r1 h count room
  | succ k =>
    exact .block (set_run enter code drop needs.nip needs.slices.user tables deep.1 r0 r3 r1 h
      count small full) fun t ⟨back, count, copies, effect⟩ =>
        .done ⟨back, count, copies, effect.weaken (Nat.zero_le _)⟩

end BtcLean.Impl.ISA.X86.PayToHash
