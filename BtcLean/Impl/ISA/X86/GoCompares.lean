import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.GoInputs

/-!
  # The runtime comparison of bytes on x86-64

  Go code calls runtime.memequal to compare two ranges of the same length. For
  64 bytes or more the routine uses vector instructions that the decoder does
  not cover, so the comparison is a contract of the runtime.

  Checked claims:
  * The routine that compares keeps its frame and learns whether the bytes
    are equal.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves every comparison of readable ranges. The answer is in
the low byte of RAX. -/
def Compares (p : Permissions) (lib : Library) (H : GoHeap) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State) (a b : List UInt8),
    GoEnter p H 0 8 btcdAMD64MemEqualBase btcdAMD64MemEqual I start s →
    Linked p I start (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody) →
    (s.regs 1).toNat = a.length → b.length = a.length →
    Span p.readable (s.regs 0) a.length → Span p.readable (s.regs 3) b.length →
    Stored (s.regs 0) a s.mem → Stored (s.regs 3) b s.mem →
    Answers lib s fun t => Back s t ∧ t.mem = s.mem ∧
      (t.regs 0).truncate 8 = if a = b then 1 else 0

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret x y : Word}
  {depth cost : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields} {u : State}
  {a b : List UInt8} {post : State → Prop}

/-- A routine compares two slices. -/
theorem Kept.compare (compares : Compares p lib H)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64MemEqualBase ret sp g m u)
    (text : Linked p I start (btcdAMD64MemEqualBase, btcdAMD64MemEqual))
    (body : Linked p I start (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody))
    (deep : 8 ≤ depth) (canonical : ret.toNat < 2 ^ 47) (leftAt : u.regs 0 = x)
    (rightAt : u.regs 3 = y) (sizeAt : u.regs 1 = word a.length) (small : a.length < 2 ^ 64)
    (even : b.length = a.length) (left : Source p H ⟨sp, depth, L.top⟩ m x a.length)
    (right : Source p H ⟨sp, depth, L.top⟩ m y b.length) (lefts : Stored x a m)
    (rights : Stored y b m)
    (next : ∀ t, Runs ret sp g t → (t.regs 0).truncate 8 = (if a = b then 1 else 0) →
      Kept p H L sp g depth I start first l cost t.mem → Served p lib post t) :
    Served p lib post u := by
  subst leftAt rightAt
  refine (compares I start u a b (at_.enter h.frame text deep (by omega) canonical) body
    (by rw [sizeAt, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]) even left.1 right.1
    (h.bytes at_ deep left lefts) (h.bytes at_ deep right rights)).run
    fun t ⟨back, mem, answer⟩ => next t (at_.back back) answer ?_
  rw [mem]
  exact h.entered at_ deep

end BtcLean.Impl.ISA.X86
