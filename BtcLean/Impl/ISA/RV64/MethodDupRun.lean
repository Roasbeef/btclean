import BtcLean.Impl.ISA.StackLoops
import BtcLean.Impl.ISA.RV64.MethodDupBlocks

/-!
  # btcd's DupN on RV64

  The opcodes DUP, 2DUP and 3DUP call DupN with the numbers one, two and three.

  Checked claims:
  * For every positive number n the run pushes a copy of the item at the index n
    less one, n times, and returns nil.
  * If the stack does not have that many items, the run returns a script error
    for an invalid stack operation.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Method.Copy (Test)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots i n : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item} {s : State}

/-- The state before `k` more passes, while the array has room for them. -/
structure Head (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (stk main : Word) (slots n k : Nat) (xs : List Item) (s : State) :
    Prop where
  /-- The frame and the stack. -/
  stage : StackStage p H layout (ranges stk main slots) sp g depth I start first stk main slots
    (kept link stk n) 0 xs s.mem
  /-- The program counter and the fixed registers. -/
  run : Runs (here + 116) sp g s
  /-- The registers of the loop. -/
  test : Test stk n k s.regs
  /-- The array has room for the copies. -/
  free : xs.length + k ≤ slots

/-- One pass reads the item and pushes a copy. -/
theorem pass {k : Nat} (needs : StackNeeds p lib H I start)
    (code : Linked p I start (here, btcdRV64DupN)) (even : link &&& ~~~1 = link)
    (small : i + 1 < 2 ^ 31) (room : H.charge 24 ≤ H.room first)
    (h : Head p H sp g link depth I start first stk main slots (i + 1) (k + 1) xs s) :
    Served p lib (fun t => xs[i]?.elim
      (MethodEnd p H layout sp g link depth I start first stk main slots t none)
      fun x => Head p H sp g link depth I start first stk main slots (i + 1) k (x :: xs) t) s := by
  have free := h.free
  have fit := h.stage.owned.small
  refine .block (compares h.stage code h.run h.test ⟨small, by omega⟩) fun u ⟨b, r, way⟩ => ?_
  rcases way with ⟨short, run⟩ | ⟨long, run, r7, r6⟩
  · rw [List.getElem?_eq_none short]
    refine .block (complains (link := link) b.stage code run (by simp [kept]))
      fun u ⟨m, ptr, k, at_, r10, r11⟩ => ?_
    refine ((b.stage.turn k).fault at_ needs.errors (by decide) r10 r11 (by decide) (by omega))
      fun t run fault b => ?_
    refine .block (refuses b code even run) fun v ⟨run, same, r10, r11⟩ => .done ⟨run, ?_⟩
    rw [r10, r11, same]
    exact ⟨fault, by simpa using b.forget (l' := []) nofun⟩
  obtain ⟨hi, x, lo, rfl, size, -⟩ := StackMoves.nip_split (i := (i : Nat)) (xs := xs)
    (by omega) (by omega)
  rw [Int.toNat_natCast] at size
  subst size
  rw [show (hi ++ x :: lo)[hi.length]? = some x by simp]
  refine .block (reads b code run r r7 r6) fun u ⟨same, run, r⟩ => ?_
  rw [← same] at b
  exact Served.block (pushes b code needs.slices.quiet run r (by omega))
    fun v ⟨run, r, b⟩ => .done ⟨b, run, r, by rw [List.length_cons]; omega⟩

/-- DupN pushes a copy of the item at the index n less one, n times. -/
theorem dup_run (enter : GoEnter p H depth 24 here btcdRV64DupN I start s)
    (code : Linked p I start (here, btcdRV64DupN)) (needs : StackNeeds p lib H I start)
    (deep : 136 ≤ depth) (at_ : s.regs 10 = stk)
    (count : (s.regs 11).truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n)
    (owned : Owned p H ⟨s.regs 2, depth, 24⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (free : xs.length + n ≤ slots)
    (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ MethodOutcome p H (s.regs 2) stk main slots 16 s.mem t
      (StackMoves.copies (n - 1) n xs)) s := by
  have fit := owned.small
  refine method_run (L := layout) (d := depth - 136) enter
    (show 136 + (depth - 136) ≤ depth by omega) (by decide) owned holds fun sp run b =>
      .block (opens b code run rfl at_ count some' (by omega)) fun u ⟨b, run, r⟩ => ?_
  have one : n - 1 + 1 = n := Nat.sub_add_cancel some'
  have head : Head p H sp (s.regs 27) _ (depth - 136) I start s.mem stk main slots (n - 1 + 1) n
      xs u := ⟨by rwa [one], run, by rwa [one], free⟩
  refine StackMoves.copies_loop (Q := fun r t => MethodEnd p H layout sp (s.regs 27) _
    (depth - 136) I start s.mem stk main slots t r) _ (fun xs s h => ?_)
    (fun k xs s => pass (depth := depth - 136) needs code enter.even (by omega) room) head
  exact Served.block (stops h.stage code enter.even h.run h.test.left)
    fun t ⟨run, same, r10, r11⟩ => .done ⟨run, r10, r11, by
      rw [same]; exact h.stage.forget nofun⟩

end BtcLean.Impl.ISA.RV64.Method.Dup
