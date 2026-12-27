import BtcLean.Impl.ISA.RV64.MethodDupGrowBlocks
import BtcLean.Impl.ISA.RV64.MethodGrowNeeds
import BtcLean.Impl.ISA.RV64.MethodRoam

/-!
  # DupN on a stack with more than 1,000 items on RV64

  Checked claims:
  * DupN returns nil, and the stack has more than 1,000 items. If the table has
    no room for the copies, it moves to a longer one.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Method.Copy (Test)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk old link : Word}
  {depth rows d n bulk : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item} {s : State}

/-- The state before `k` more passes. The table has room for the copies, or it is still the old
one. -/
def Along (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (stk old : Word) (rows n bulk k : Nat) (xs : List Item) (s : State) :
    Prop :=
  Runs (here + 116) sp g s ∧ Test stk n k s.regs ∧ ∃ qs main slots cost,
    Roaming p H layout qs sp g depth I start first stk old rows main slots (kept link stk n) cost xs
      s.mem ∧ cost ≤ bulk ∧ (xs.length + k ≤ slots ∨ main = old ∧ slots = rows ∧ cost = 0)

/-- One pass pushes a copy, also if the table is full. -/
theorem along {k : Nat} (needs : GrowNeeds p lib H d I start)
    (code : Linked p I start (here, btcdRV64DupN)) (deep : d ≤ depth) (some' : 0 < n)
    (few : n ≤ 3 ∧ k < 3) (large : 1003 ≤ rows ∧ rows < 2 ^ 30)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I stk 24 first)
    (price : ∀ k ≤ 2 * rows, H.charge (24 * k) ≤ bulk) (room : bulk ≤ H.room first)
    (many : 3 ≤ xs.length)
    (h : Along p H sp g link depth I start first stk old rows n bulk (k + 1) xs s) :
    Served p lib (fun t => ∃ x, Along p H sp g link depth I start first stk old rows n bulk k
      (x :: xs) t) s := by
  obtain ⟨run, test, qs, main, slots, cost, r, le, free⟩ := h
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  refine .block (compares r.stage code run test ⟨by omega, by omega⟩) fun u ⟨b, test, way⟩ => ?_
  obtain ⟨long, run, r7, r6⟩ := way.resolve_left fun ⟨short, _⟩ => by omega
  obtain ⟨hi, x, lo, rfl, size, -⟩ := StackMoves.nip_split (i := (i : Nat)) (xs := xs)
    (by omega) (by omega)
  rw [Int.toNat_natCast] at size
  subst size
  refine .block (reads b code run test r7 r6) fun u ⟨same, run, loaded⟩ => ?_
  rw [← same] at b
  generalize hi ++ x :: lo = xs at *
  by_cases fits : xs.length < slots
  · refine .block (pushes b code needs.quiet run loaded fits) fun v ⟨run, test, b⟩ => .done ?_
    refine ⟨x, run, test, qs, main, slots, cost, ⟨b, r.free⟩, le, free.imp_left fun _ => ?_⟩
    rw [List.length_cons]
    omega
  obtain ⟨rfl, rfl, rfl⟩ : main = old ∧ slots = rows ∧ cost = 0 := free.resolve_left (by omega)
  have full : xs.length = slots := by have := b.holds.room; omega
  refine .block (asks b code run loaded full (by omega))
    fun v ⟨m, k1, at_, v10, sizes, type⟩ => ?_
  refine b.grow needs.grows k1 at_ needs.jump needs.body needs.type deep (by decide) v10 sizes type
    large.1 large.2 (fun k le => by have := price k le; omega) (of_decide_eq_true rfl) (by decide)
    fun w cap run w11 w12 grown => ?_
  have lined := grown.stage.owned.lined.1
  refine .block (renews grown.stage.stage code needs.quiet run rfl w11 w12
    (header.after grown.stage.stage.effect.grown) lined (List.mem_append_right _ (.head _)))
    fun y ⟨run, test, row, c, e, words⟩ => ?_
  have moved := grown.roams r.free header large.2 c e words
  have size := grown.size
  refine .block (appends moved.stage code needs.quiet run (by omega) test (full ▸ row))
    fun z ⟨run, test, b⟩ => .done ⟨x, run, test, _, _, _, _, ⟨b, moved.free⟩, ?_, .inl ?_⟩
  · have := price cap size.2
    omega
  · rw [List.length_cons]
    omega

/-- DupN on a stack with more items than the limit. -/
theorem dup_crowded (enter : GoEnter p H depth 24 here btcdRV64DupN I start s)
    (code : Linked p I start (here, btcdRV64DupN)) (needs : GrowNeeds p lib H d I start)
    (deep : 136 + d ≤ depth) (at_ : s.regs 10 = stk)
    (count : (s.regs 11).truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n) (few : n ≤ 3)
    (owned : Owned p H ⟨s.regs 2, depth, 24⟩ I stk old rows s.mem)
    (holds : Holds s.mem stk old rows xs)
    (header : GoOwned p H ⟨s.regs 2, depth, 24⟩ I stk 24 s.mem) (many : 1000 < xs.length)
    (large : 1003 ≤ rows ∧ rows < 2 ^ 30) (price : ∀ k ≤ 2 * rows, H.charge (24 * k) ≤ bulk)
    (room : bulk ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Crowded H (s.regs 2) stk old rows 16 bulk s.mem t) s := by
  refine crowded_run (L := layout) (d := depth - 136) enter
    (show 136 + (depth - 136) ≤ depth by omega) (by decide) owned holds header
    fun sp run header r => .block (opens r.stage code run rfl at_ count some' (by omega))
      fun u ⟨b, run, test⟩ => ?_
  have first : Along p H sp (s.regs 27) (s.regs 1) (depth - 136) I start s.mem stk
      old rows n bulk n xs u :=
    ⟨run, test, [], old, rows, 0, ⟨b, nofun⟩, Nat.zero_le _, .inr ⟨rfl, rfl, rfl⟩⟩
  have all (k : Nat) (le : k ≤ n) : ∀ ys v, 1000 < ys.length →
      Along p H sp (s.regs 27) (s.regs 1) (depth - 136) I start s.mem stk old rows
        n bulk k ys v →
      Served p lib (fun t => ∃ zs, 1000 < zs.length ∧ Along p H sp (s.regs 27)
        (s.regs 1) (depth - 136) I start s.mem stk old rows n bulk 0 zs t) v := by
    induction k with
    | zero => exact fun ys v many h => .done ⟨ys, many, h⟩
    | succ k ih =>
      exact fun ys v many h => (along needs code (by omega) some' (by omega) large header price room
        (by omega) h).bind fun t ⟨x, h⟩ =>
          ih (by omega) (x :: ys) t (by rw [List.length_cons]; omega) h
  refine (all n le_rfl xs u many first).bind
    fun v ⟨ys, many, run, test, qs, main, slots, cost, r, le, _⟩ => ?_
  exact Served.block (stops r.stage code enter.even run test.left)
    fun t ⟨run, same, r10, _⟩ => .done ⟨run, r10, qs, main, slots, _, cost, ys, le, many,
      by rw [same]; exact r⟩

end BtcLean.Impl.ISA.RV64.Method.Dup
