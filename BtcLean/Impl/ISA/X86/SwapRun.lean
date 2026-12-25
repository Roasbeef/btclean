import BtcLean.Impl.ISA.StackLoops
import BtcLean.Impl.ISA.X86.SwapBlocks

/-!
  # btcd's SwapN on x86-64

  The opcodes SWAP and 2SWAP call SwapN with the numbers one and two.

  Checked claims:
  * For every positive number n the run moves the item at the index 2n less
    one to the top, n times, and returns nil.
  * If the stack does not have that many items, the run returns a script error
    for an invalid stack operation.
-/

namespace BtcLean.Impl.ISA.X86.Swap

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link : Word}
  {depth slots d i n : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item} {s : State}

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
  object : s.regs 0 = stk
  /-- The number of passes. -/
  count : (s.regs 3).truncate 32 = BitVec.ofNat 32 k ∧ k < 2 ^ 31
  /-- The index. -/
  index : (s.regs 1).truncate 32 = BitVec.ofNat 32 i

/-- One pass calls nipN and pushes the item again. -/
theorem pass {k : Nat} (needs : StackNeeds p lib H d I start)
    (code : Linked p I start (here, btcdAMD64SwapN)) (deep : 152 + d ≤ depth ∧ 216 ≤ depth)
    (canonical : link.toNat < 2 ^ 47) (low : i < 2 ^ 31) (room : H.charge 24 ≤ H.room first)
    (h : Head p H sp g link depth I start first stk main slots i (k + 1) xs s) :
    Served p lib (fun t => (StackMoves.nip i xs).elim
      (MethodEnd p H layout sp g link depth I start first stk main slots t none)
      fun r => Head p H sp g link depth I start first stk main slots i k (r.1 :: r.2) t) s := by
  have user := needs.slices.user
  refine .block (asks h.stage code user (by omega) h.run h.object h.count.1 h.count.2 h.index low)
    fun u ⟨m, b, at_, r0, r3⟩ => ?_
  refine b.nip at_ needs deep (by decide) r0 r3 (by omega)
    (by simp [kept, Segwit.Avoid, Layout.top]) (by decide) (fun t x ys eq run popped b => ?_)
    fun t eq run fault b => ?_
  · have less : ys.length < slots := by
      have few := h.stage.holds.room
      have := StackMoves.nip_length eq
      omega
    refine .block (pushes b code user needs.slices.quiet run popped less)
      fun v ⟨run, r0, r3, r1, b⟩ => .done ?_
    rw [eq]
    exact ⟨b, run, r0, ⟨r3, by have := h.count.2; omega⟩, r1⟩
  refine .block (fails (b.stage.forget (by simp [kept])) code user canonical run fault.ne_nil)
    fun v ⟨run, same, r0, r3⟩ => .done ?_
  rw [eq]
  refine ⟨run, ?_⟩
  rw [r0, r3, same]
  exact ⟨fault, by simpa using b.stage.forget (l' := []) nofun⟩

/-- SwapN moves the item at the index 2n less one to the top, n times. -/
theorem swap_run (enter : GoEnter p H depth 24 here btcdAMD64SwapN I start s)
    (code : Linked p I start (here, btcdAMD64SwapN)) (needs : StackNeeds p lib H d I start)
    (deep : 280 + d ≤ depth ∧ 344 ≤ depth) (at_ : s.regs 0 = stk)
    (count : (s.regs 3).truncate 32 = BitVec.ofNat 32 n) (some' : 0 < n) (small : 2 * n < 2 ^ 31)
    (owned : Owned p H ⟨s.regs 4, depth, 24⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ MethodOutcome p H (s.regs 4) stk main slots 16 s.mem t
      (StackMoves.moves (2 * n - 1 : Nat) n xs)) s := by
  have user := needs.slices.user
  refine method_run (L := layout) (d := depth - 128) enter
    (show 128 + (depth - 128) ≤ depth by omega) (by decide) owned holds fun sp run b =>
      .block (opens b code user run at_ count some' (by omega)) fun u ⟨b, run, r0, r3, r1⟩ => ?_
  have head : Head p H sp (s.regs 14) _ (depth - 128) I start s.mem stk main slots (2 * n - 1) n
      xs u := ⟨b, run, r0, ⟨r3, by omega⟩, r1⟩
  refine StackMoves.moves_loop (Q := fun r t => MethodEnd p H layout sp (s.regs 14) _ (depth - 128)
    I start s.mem stk main slots t r) _ (fun xs s h => ?_)
    (fun k xs s => pass (depth := depth - 128)
      (i := 2 * n - 1) needs code (by omega) enter.canonical (by omega) room) head
  exact Served.block (stops h.stage code user enter.canonical h.run h.count.1)
    fun t ⟨run, same, r0, r3⟩ => .done ⟨run, r0, r3, by rw [same]; exact h.stage.forget nofun⟩

end BtcLean.Impl.ISA.X86.Swap
