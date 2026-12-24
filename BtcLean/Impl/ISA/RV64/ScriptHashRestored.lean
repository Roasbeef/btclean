import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.RV64.Call

/-!
  # The memory when Step turns to the redeem script on RV64

  Step has extended the script list and restored the saved stack without its
  last item. This record describes the memory at the tokenizer setup. It
  contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The memory `heap` after Step restored `n` headers from `q` to the stack
array at `main`. The new script list is at `arr`. The memory `m` is the one
after the parse check of the redeem script. -/
structure Restored (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm main q arr data len cap : Word) (n : Nat) (m heap : Memory) : Prop where
  /-- The inputs and the frame. -/
  frame : GoFrame p H a g I m heap
  /-- The engine. -/
  engine : GoOwned p H a I vm 440 heap
  /-- The stack array. -/
  stack : GoOwned p H a I main (24 * 1003) heap
  /-- The new list. -/
  list : GoOwned p H a I arr 96 heap ∧ arr.toNat % 8 = 0 ∧
    DisjointRead arr 96 vm 440 ∧ DisjointRead arr 96 main (24 * 1003)
  /-- The growth takes one allocation from the heap. -/
  grown : H.Grown (H.charge 96) m heap
  /-- The engine refers to the new list with three entries. -/
  fields : readLE heap (vm + 128) 8 = arr ∧ readLE heap (vm + 136) 8 = 3 ∧
    readLE heap (vm + 144) 8 = 4 ∧ readLE heap (vm + 168) 8 = 0
  /-- The third entry is the redeem script. -/
  redeem : readLE heap (arr + 48) 8 = data ∧ readLE heap (arr + 56) 8 = len ∧
    readLE heap (arr + 64) 8 = cap
  /-- The first two entries are the old ones. -/
  old : ∀ i, i < 48 → heap (arr + word i) = m (readLE m (vm + 128) 8 + word i)
  /-- The stack has `n` items. -/
  size : readLE heap (vm + 296) 8 = word n
  /-- Their headers are the saved ones. -/
  items : ∀ j, j < n → ∀ x ∈ [(0 : Word), 8, 16],
    readLE heap (main + word (24 * j) + x) 8 = readLE m (q + word (24 * j) + x) 8
  /-- The other engine fields are unchanged. -/
  other : ∀ off k, off + k ≤ 440 → (off + k ≤ 128 ∨ 152 ≤ off) → (off + k ≤ 168 ∨ 176 ≤ off) →
    (off + k ≤ 296 ∨ 304 ≤ off) → readLE heap (vm + word off) k = readLE m (vm + word off) k
  /-- The return address of Step and the part of its frame above the argument
  space are unchanged. -/
  slots : ∀ off, off = 0 ∨ 48 ≤ off → off + 8 ≤ 296 →
    readLE heap (a.sp + word off) 8 = readLE m (a.sp + word off) 8

end BtcLean.Impl.ISA.RV64.ScriptHash
