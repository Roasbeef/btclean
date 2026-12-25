import BtcLean.Impl.ISA.LoopAdvance
import BtcLean.Impl.ISA.LoopSpared
import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.LoopRounds
import BtcLean.Impl.ISA.X86.PayToHashTail

/-!
  # Step's own frame at the end of a script on x86-64

  The proofs about the end of a script describe the engine by a list of its
  fields. This module derives that list from the state of the general loop, and
  it brings the changes back to the loop.

  Checked claims:
  * The frame of Step and its three known words are such a frame.
  * The state of the loop gives the engine with the list of its fields.
  * What Step changes with this frame is a change of the loop.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (DisjointRead Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (View movedWords)

/-- The frame of Step and its argument slot. -/
abbrev stepFrame : Layout := ⟨248, 8⟩

/-- The words that Step keeps in it. -/
abbrev stepLinks (vm back : Word) : Fields := [(232, 8, vm + 176), (248, 8, back), (256, 8, vm)]

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g vm back link : Word}
  {I : Word → Prop} {m heap out : Memory} {rs : List (Word × Nat)} {cost : Nat} {j : Job}
  {w : Turn}

/-- Step can work with this frame. -/
theorem held_step : PayToHash.Tail.Held stepFrame vm (stepLinks vm back) :=
  ⟨by decide, by simp, of_decide_eq_true rfl⟩

/-- Step has its frame. -/
theorem stands (f : GoFrame p H a g I m heap) (deep : 248 ≤ a.depth) (top : 16 ≤ a.top)
    (keeps : Keeps back vm a.sp heap) :
    Kept p H stepFrame (a.sp - word 248) g (a.depth - 248) I m heap (stepLinks vm back) 0 heap where
  frame := f.callee (k := 248) (by omega) (by change 264 ≤ _; omega) rfl
  effect := .refl
  holds q mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact keeps.2.1
    · exact keeps.1
    · exact keeps.2.2
  inside q mem := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

/-- The known words of the frame. -/
theorem keeps_of {start first : Memory} {depth : Nat}
    (k : Kept p H stepFrame (a.sp - word 248) g depth I start first (stepLinks vm back) cost m) :
    Keeps back vm a.sp m :=
  ⟨known% k 248 8 (back), known% k 232 8 (vm + 176), known% k 256 8 (vm)⟩

/-- Equal words consist of equal bytes. -/
theorem same_word {b : Word} (same : readLE heap b 8 = readLE m b 8) :
    ∀ x, Hits (b, 8) x → heap x = m x := by
  intro x hit
  obtain ⟨i, lt, rfl⟩ := hit.offset
  have one := readLE_byte heap b (w := 8) le_rfl lt
  have two := readLE_byte m b (w := 8) le_rfl lt
  rw [same] at one
  exact one.symm.trans two

/-- What Step changes with its frame, as the loop sees it. -/
theorem lifted (f : GoFrame p H a g I m m) (deep : 248 ≤ a.depth)
    (e : GoEffect p writerAssert H (a.sp - word 248)
      (rs ++ stepFrame.area (a.sp - word 248)) cost m heap)
    (one : Keeps back vm a.sp m) (two : Keeps back vm a.sp heap) :
    GoSpent H a.sp rs cost m heap := by
  have floor := f.held.deep
  have base : (a.sp - word 248).toNat = a.sp.toNat - 248 := StackArea.below_nat (by omega)
  refine ⟨e.grown, fun x safe away => ?_⟩
  by_cases slot : Hits (a.sp - word 248 + word 256, 8) x
  · exact same_word (two.2.2.trans one.2.2.symm) x slot
  refine e.kept x (safe.deeper (by rw [base]; omega)) fun r mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact away r mem
  simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have := x.isLt
    have := a.sp.isLt
    dsimp only
    rw [BitVec.toNat_sub, base]
    rcases safe.high with low | high <;> omega
  · exact Nat.not_lt.mp slot

/-- The words of the loop's frame survive changes that do not touch the stack
area. -/
theorem Holding.lifted (k : Holding link vm a.sp m) (f : GoFrame p H a g I m m)
    (top : 48 ≤ a.top) (e : GoSpent H a.sp rs cost m heap)
    (own : ∀ r ∈ rs, GoOwned p H a I r.1 r.2 m) : Holding link vm a.sp heap := by
  have slot (off : Nat) (fits : off + 8 ≤ 48) :
      readLE heap (a.sp + word off) 8 = readLE m (a.sp + word off) 8 :=
    e.read (f.slot (by omega)) fun r mem => ((own r mem).frame f (off := off) (l := 8)
      (by omega)).flip
  exact ⟨(slot 32 (by decide)).trans k.1, (slot 40 (by decide)).trans k.2⟩

/-- The fields of the engine, read from the memory. The main stack has `n`
items. -/
def viewOf (m : Memory) (vm : Word) (n : Nat) : View where
  flags := readLE m (vm + word 0) 4
  list := readLE m (vm + word 128) 8
  count := readLE m (vm + word 136) 8
  limit := readLE m (vm + word 144) 8
  index := readLE m (vm + word 152) 8
  ordinal := readLE m (vm + word 160) 8
  separator := readLE m (vm + word 168) 8
  saved := (readLE m (vm + word 264) 8, readLE m (vm + word 272) 8, readLE m (vm + word 280) 8)
  items := n
  counted := readLE m (vm + word 376) 8
  script := (readLE m (vm + word 176) 8, readLE m (vm + word 184) 8, readLE m (vm + word 192) 8)
  offset := readLE m (vm + word 204) 4
  seen := readLE m (vm + word 208) 4
  tx i := readLE m (vm + word (8 + 8 * i)) 8
  input := readLE m (vm + word 72) 8
  cache := readLE m (vm + word 88) 8
  fault := readLE m (vm + word 256) 8

/-- The fields that Step expects at the end of a script of a P2SH input. The
script leaves no open conditional, and the altstack is empty. -/
structure Quiet (vm main : Word) (n : Nat) (m : Memory) : Prop where
  /-- The version of the script. -/
  version : readLE m (vm + 80) 2 = 0
  /-- The mark of a P2SH input. -/
  marked : readLE m (vm + 82) 1 = 1
  /-- The tokenizer has no error. -/
  clear : readLE m (vm + 248) 8 = 0
  /-- The slice of the main stack. -/
  stack : readLE m (vm + 288) 8 = main ∧ readLE m (vm + 296) 8 = word n ∧
    readLE m (vm + 304) 8 = word 1003
  /-- Numbers need not have their minimal encoding. -/
  lax : readLE m (vm + 312) 1 = 0
  /-- The altstack. -/
  altStack : readLE m (vm + 328) 8 = 0
  /-- The open conditionals. -/
  closed : readLE m (vm + 360) 8 = 0
  /-- The input has no witness program. -/
  plain : readLE m (vm + 392) 8 = 0
  /-- It has no script path. -/
  tap : readLE m (vm + 424) 8 = 0

/-- The list of the fields. -/
theorem Quiet.fields {main : Word} {n : Nat} (q : Quiet vm main n m) :
    Segwit.Holds m vm ((viewOf m vm n).fields main) := by
  simp only [Segwit.Holds, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, q.version, q.marked, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, q.clear, rfl, rfl, rfl, rfl, q.stack.1, q.stack.2.1,
    q.stack.2.2, q.lax, q.altStack, q.closed, rfl, q.plain, q.tap⟩

end BtcLean.Impl.ISA.X86.Loop
