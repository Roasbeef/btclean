import BtcLean.Impl.ISA.X86.DeletionFinish
import BtcLean.Impl.ISA.X86.DeletionGiven
import BtcLean.Impl.ISA.X86.DeletionHeld
import BtcLean.Impl.ISA.X86.DeletionNeeds

/-!
  # The copies of FindAndDelete on x86-64

  Go computes the start of a slice without a branch. If the offset is the
  capacity, the start is the base of the slice, and the slice is empty.

  Checked claims:
  * The loop appends the bytes between its two offsets and reaches the test.
  * An interval of the script is equal to the pattern exactly if the pattern
    is a prefix of the remaining script.
-/

namespace BtcLean.Impl.ISA.X86.Deletion

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {sp g link src pat : Word}
  {buf : Word} {depth cap pos cut : Nat} {I : Word → Prop} {start first m : Memory}
  {code pattern out : List UInt8} {changed : Bool} {s : State} {post : State → Prop}

/-- The state at the copy of the pending bytes. -/
def Copying (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (link src pat buf : Word) (code pattern : List UInt8)
    (cap pos cut : Nat) (out : List UInt8) (changed : Bool) (s : State) : Prop :=
  Runs (here + 153) sp g s ∧ Loads buf code.length out.length cut pos changed s.regs ∧
    Held p H sp g depth I start first buf code.length out
      (args link src code.length cap pat pattern.length) s.mem ∧
    Spend.Deletion code pattern pos cut out changed

/-- The state at the test for an occurrence. -/
def Testing (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (link src pat buf : Word) (code pattern : List UInt8)
    (cap pos : Nat) (out : List UInt8) (changed : Bool) (s : State) : Prop :=
  Runs (here + 356) sp g s ∧ Tests code.length pattern.length pos changed s.regs ∧
    Held p H sp g depth I start first buf code.length out
      (outs buf code.length out.length ++ args link src code.length cap pat pattern.length)
      s.mem ∧
    Spend.Deletion code pattern pos pos out changed

/-- An interval of the script at the address that Go computes. -/
theorem piece (source : Source p H a m src code.length) (stored : Stored src code m)
    (order : cut ≤ pos ∧ pos ≤ code.length) (fits : code.length ≤ cap) :
    Source p H a m (src + word (if cut < cap then cut else 0))
        (Spend.scriptChunk code cut pos).length ∧
      Stored (src + word (if cut < cap then cut else 0)) (Spend.scriptChunk code cut pos) m := by
  rw [Spend.scriptChunk_length order.2]
  by_cases low : cut < cap
  · rw [ite_eq_left low]
    exact ⟨source.part cut _ (by omega), stored.interval order.2⟩
  rw [ite_eq_right low, show pos - cut = 0 by omega]
  refine ⟨source.part 0 0 (Nat.zero_le _), fun i hi => ?_⟩
  rw [Spend.scriptChunk_length order.2] at hi
  omega

/-- The comparison decides whether the pattern occurs at the offset. -/
theorem occurs : Spend.scriptChunk code pos (pos + pattern.length) = pattern ↔
    pattern <+: code.drop pos := by
  rw [Spend.scriptChunk, List.drop_take, Nat.add_sub_cancel_left, List.prefix_iff_eq_take]
  exact eq_comm

/-- The addresses in the code of the routine are canonical. -/
theorem canonical {k : Nat} (small : k ≤ 854) : (here + word k).toNat < 2 ^ 47 := by
  have base : here.toNat = 0x78d180 := by decide
  rw [BitVec.toNat_add, base, word, BitVec.toNat_ofNat]
  omega

/-- The loop copies the pending bytes and reaches the test. -/
theorem Copying.append (now : Copying p H sp g depth I start first link src pat buf code pattern
      cap pos cut out changed s) (needs : Needs p lib H depth I start)
    (given : Given p H ⟨sp, depth, layout.top⟩ first src pat code pattern cap)
    (next : ∀ t, Testing p H sp g depth I start first link src pat buf code pattern cap pos
      (out ++ Spend.scriptChunk code cut pos) changed t → Served p lib post t) :
    Served p lib post s := by
  obtain ⟨run, loads, held, plan⟩ := now
  have deep := needs.deep
  have bound := given.bound
  have fits := given.fits
  have order := plan.order
  have room := plan.room
  have size := Spend.scriptChunk_length (cut := cut) order.2
  refine .block (copy held.kept.rebase needs.code needs.user (by omega) run loads
    ⟨order.1, order.2, given.fits, given.limit⟩ (by omega))
    fun t ⟨q, k, at_, dst, from', count⟩ => ?_
  have held := held.join k
  obtain ⟨source, bytes⟩ := piece (held.kept.source given.source)
    (fun i hi => (held.kept.same given.source i hi).trans (given.stored i hi)) order fits
  refine held.kept.append needs.copies at_ needs.move (by omega) (canonical (k := 315) (by decide))
    held.own held.free held.stored dst from' (by rw [count, size]) (by omega) (by omega) source
    bytes fun u run kept own stored => ?_
  refine .block (copied kept.rebase needs.code needs.user run) fun v ⟨run, tests, mem⟩ => ?_
  refine next v ⟨run, tests, ?_, plan.copy⟩
  rw [mem, List.length_append, size]
  exact ⟨kept.forget fun q mem => by
    simp only [List.cons_append, List.mem_cons] at mem ⊢
    tauto, own, held.free, stored, by rw [List.length_append]; omega⟩

end BtcLean.Impl.ISA.X86.Deletion
