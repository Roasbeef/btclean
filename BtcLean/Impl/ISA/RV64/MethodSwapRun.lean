import BtcLean.Impl.ISA.StackLoops
import BtcLean.Impl.ISA.RV64.MethodSwapBlocks

/-!
  # btcd's SwapN on RV64

  The opcodes SWAP and 2SWAP call SwapN with the numbers one and two.

  Checked claims:
  * For every positive number n the run moves the item at the index 2n less
    one to the top, n times, and returns nil.
  * If the stack does not have that many items, the run returns a script error
    for an invalid stack operation.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Swap

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots i n : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item} {s : State}

/-- The state before `k` more passes. -/
structure Head (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (stk main : Word) (slots i k : Nat) (xs : List Item) (s : State) :
    Prop where
  /-- The frame and the stack. -/
  stage : StackStage p H layout (ranges stk main slots) sp g depth I start first stk main slots
    (kept link stk i) 0 xs s.mem
  /-- The program counter and the fixed registers. -/
  run : Runs (here + 128) sp g s
  /-- The stack object. -/
  object : s.regs 10 = stk
  /-- The number of passes. -/
  count : (s.regs 11).truncate 32 = BitVec.ofNat 32 k ∧ k < 2 ^ 31
  /-- The index. -/
  index : (s.regs 5).truncate 32 = BitVec.ofNat 32 i

/-- One pass calls nipN and pushes the item again. -/
theorem pass {k : Nat} (needs : StackNeeds p lib H I start)
    (code : Linked p I start (here, btcdRV64SwapN)) (deep : 192 ≤ depth)
    (even : link &&& ~~~1 = link) (low : i < 2 ^ 31) (room : H.charge 24 ≤ H.room first)
    (h : Head p H sp g link depth I start first stk main slots i (k + 1) xs s) :
    Served p lib (fun t => (StackMoves.nip i xs).elim
      (MethodEnd p H layout sp g link depth I start first stk main slots t none)
      fun r => Head p H sp g link depth I start first stk main slots i k (r.1 :: r.2) t) s := by
  refine .block (asks h.stage code h.run h.object h.count.1 h.count.2 h.index low)
    fun u ⟨m, b, at_, r10, r11⟩ => ?_
  refine b.nip at_ needs deep (by decide) r10 r11 (by omega)
    (by simp [kept, Segwit.Avoid, Layout.top]) (by decide) (fun t x ys eq run popped next => ?_)
    fun t eq run fault next => ?_
  · have less : ys.length < slots := by
      have few := h.stage.holds.room
      have := StackMoves.nip_length eq
      omega
    refine .block (pushes next code needs.slices.quiet run popped less)
      fun v ⟨run, r10, r11, r5, last⟩ => .done ?_
    rw [eq]
    exact ⟨last, run, r10, ⟨r11, by have := h.count.2; omega⟩, r5⟩
  refine .block (fails (next.stage.forget (by simp [kept])) code even run fault.ne_nil)
    fun v ⟨run, same, r10, r11⟩ => .done ?_
  rw [eq]
  refine ⟨run, ?_⟩
  rw [r10, r11, same]
  exact ⟨fault, by simpa using next.stage.forget (l' := []) nofun⟩

/-- SwapN moves the item at the index 2n less one to the top, n times. -/
theorem swap_run (enter : GoEnter p H depth 24 here btcdRV64SwapN I start s)
    (code : Linked p I start (here, btcdRV64SwapN)) (needs : StackNeeds p lib H I start)
    (deep : 328 ≤ depth) (at_ : s.regs 10 = stk)
    (count : (s.regs 11).truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n) (small : 2 * n < 2 ^ 31)
    (owned : Owned p H ⟨s.regs 2, depth, 24⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ MethodOutcome p H (s.regs 2) stk main slots 16 s.mem t
      (StackMoves.moves (2 * n - 1 : Nat) n xs)) s := by
  refine method_run (L := layout) (d := depth - 136) enter
    (show 136 + (depth - 136) ≤ depth by omega) (by decide) owned holds fun sp run b =>
      .block (opens b code run rfl at_ count some' (by omega)) fun u ⟨b, run, r10, r11, r5⟩ => ?_
  have head : Head p H sp (s.regs 27) _ (depth - 136) I start s.mem stk main slots
      (2 * n - 1) n xs u := ⟨b, run, r10, ⟨r11, by omega⟩, r5⟩
  refine StackMoves.moves_loop (Q := fun r t => MethodEnd p H layout sp (s.regs 27) _
    (depth - 136) I start s.mem stk main slots t r) _ (fun xs s h => ?_)
    (fun k xs s => pass (depth := depth - 136) (i := 2 * n - 1) needs code (by omega)
      enter.even (by omega) room) head
  exact Served.block (stops h.stage code enter.even h.run h.count.1)
    fun t ⟨run, same, r10, r11⟩ => .done ⟨run, r10, r11, by
      rw [same]; exact h.stage.forget nofun⟩

end BtcLean.Impl.ISA.RV64.Method.Swap
