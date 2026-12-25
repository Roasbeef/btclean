import BtcLean.Impl.ISA.StackLoops
import BtcLean.Impl.ISA.X86.DupBlocks
import BtcLean.Impl.ISA.X86.StackFault

/-!
  # btcd's DupN on x86-64

  The opcodes DUP, 2DUP and 3DUP call DupN with the numbers one, two and three.

  Checked claims:
  * For every positive number n the run pushes a copy of the item at the index n
    less one, n times, and returns nil.
  * If the stack does not have that many items, the run returns a script error
    for an invalid stack operation.
-/

namespace BtcLean.Impl.ISA.X86.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d n : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item} {s : State}

/-- The state before `k` more passes, while the array has room for them. -/
structure Head (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (stk main : Word) (slots n k : Nat) (xs : List Item) (s : State) :
    Prop where
  /-- The frame and the stack. -/
  stage : StackStage p H layout (ranges stk main slots) sp g depth I start first stk main slots
    (kept link stk n) 0 xs s.mem
  /-- The program counter and the fixed registers. -/
  run : Runs (here + 111) sp g s
  /-- The registers of the loop. -/
  test : Test stk n k s.regs
  /-- The array has room for the copies. -/
  free : xs.length + k ≤ slots

/-- One pass reads the item and pushes a copy. -/
theorem pass {k : Nat} (needs : StackNeeds p lib H d I start)
    (code : Linked p I start (here, btcdAMD64DupN)) (deep : 8 + d ≤ depth ∧ 8 ≤ depth)
    (canonical : link.toNat < 2 ^ 47) (some' : 0 < n) (small : n < 2 ^ 31)
    (room : H.charge 24 ≤ H.room first)
    (h : Head p H sp g link depth I start first stk main slots n (k + 1) xs s) :
    Served p lib (fun t => xs[n - 1]?.elim
      (MethodEnd p H layout sp g link depth I start first stk main slots t none)
      fun x => Head p H sp g link depth I start first stk main slots n k (x :: xs) t) s := by
  have user := needs.slices.user
  have free := h.free
  have fit := h.stage.owned.small
  refine .block (compares h.stage code user h.run h.test some' ⟨small, by omega⟩)
    fun u ⟨b, r, way⟩ => ?_
  rcases way with ⟨short, run⟩ | ⟨long, run, r8, r2⟩
  · rw [List.getElem?_eq_none short]
    refine .block (complains (link := link) b.stage code user deep.2 run (by simp [kept]))
      fun u ⟨m, ptr, k, at_, r0, r3⟩ => ?_
    refine ((b.stage.turn k).fault at_ needs deep.1 (by decide) r0 r3 (by decide) (by decide)
      (by omega)) fun t run fault b => ?_
    refine .block (refuses b code user canonical run) fun v ⟨run, same, r0, r3⟩ => .done ⟨run, ?_⟩
    rw [r0, r3, same]
    exact ⟨fault, by simpa using b.forget (l' := []) nofun⟩
  obtain ⟨hi, x, lo, rfl, size, -⟩ := StackMoves.nip_split (i := (n - 1 : Nat)) (xs := xs)
    (by omega) (by omega)
  rw [Int.toNat_natCast] at size
  rw [← size] at r2
  have item : (hi ++ x :: lo)[n - 1]? = some x := by rw [← size]; simp
  rw [item]
  refine .block (reads b code user run r r8 r2) fun u ⟨same, run, r⟩ => ?_
  rw [← same] at b
  exact Served.block (pushes b code user needs.slices.quiet run r (by omega))
    fun v ⟨run, r, b⟩ => .done ⟨b, run, r, by rw [List.length_cons]; omega⟩

/-- DupN pushes a copy of the item at the index n less one, n times. -/
theorem dup_run (enter : GoEnter p H depth 24 here btcdAMD64DupN I start s)
    (code : Linked p I start (here, btcdAMD64DupN)) (needs : StackNeeds p lib H d I start)
    (deep : 136 + d ≤ depth ∧ 136 ≤ depth) (at_ : s.regs 0 = stk)
    (count : (s.regs 3).truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n)
    (owned : Owned p H ⟨s.regs 4, depth, 24⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (free : xs.length + n ≤ slots)
    (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ MethodOutcome p H (s.regs 4) stk main slots 16 s.mem t
      (StackMoves.copies (n - 1) n xs)) s := by
  have user := needs.slices.user
  have fit := owned.small
  refine method_run (L := layout) (d := depth - 128) enter
    (show 128 + (depth - 128) ≤ depth by omega) (by decide) owned holds fun sp run b =>
      .block (opens b code user run at_ count some' (by omega)) fun u ⟨b, run, r⟩ => ?_
  have head : Head p H sp (s.regs 14) _ (depth - 128) I start s.mem stk main slots n n xs u :=
    ⟨b, run, r, free⟩
  refine StackMoves.copies_loop (Q := fun r t => MethodEnd p H layout sp (s.regs 14) _
    (depth - 128) I start s.mem stk main slots t r) _ (fun xs s h => ?_)
    (fun k xs s => pass (depth := depth - 128) needs code (by omega) enter.canonical some'
      (by omega) room) head
  exact Served.block (stops h.stage code user enter.canonical h.run h.test.left)
    fun t ⟨run, same, r0, r3⟩ => .done ⟨run, r0, r3, by rw [same]; exact h.stage.forget nofun⟩

end BtcLean.Impl.ISA.X86.Dup
