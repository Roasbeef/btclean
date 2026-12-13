import BtcLean.Impl.ISA.RV64.GetOpCapacity
import BtcLean.Impl.ISA.RV64.GetOpCopy

/-!
  # Copying into the new RV64 allocation

  The allocator returns a data pointer. The linked code reloads
  the two output references from its own frame and copies the
  entire push before testing the old pointer.

  Checked claims:
  * From the allocation continuation, a positive payload reaches the
    old buffer test after exactly the requested bytes have been copied.
  * The output references, decoded opcode, length and new allocation
    are available there. Disjoint reads retain their original values.
  * Both reloads and the entire copy respect a supplied permission map.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {base vec src fresh : Word} {w : Area} {m : Memory} {r initial : Nat → Word}
  {n : Nat} {op : UInt8}

/-- The linked code tests whether it has to release the previous buffer
after successfully copying the whole payload. -/
def Copied (base vec src fresh : Word) (w : Area) (initial : Nat → Word) (m : Memory)
    (op : UInt8) (n : Nat) (s : State) : Prop :=
  s.pc = base + 350 ∧ HeldAt vec w initial s.regs ∧ s.regs 19 = word op.toNat ∧
    s.regs 20 = word n ∧ s.regs 21 = word n ∧ s.regs 22 = fresh ∧
    Copy.Prefix m s.mem src fresh n n

/-- After allocation, both reloads and the entire copy reach the old buffer
test with fetch and data permissions checked when supplied. -/
theorem afterAllocWithAccess {mode : Option Permissions}
    (hm : Mapped base coreRV64GetOp m)
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (reload : Need mode (fun p => DataAccess p.readable w.sp 8 ∧
      DataAccess p.readable (w.sp + 8) 8))
    (payload : Need mode (fun p => Span p.readable src n ∧ Span p.writable fresh n))
    (safe : DisjointRead fresh n base coreRV64GetOp.size)
    (apart : DisjointRead fresh n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (held : HeldAt vec w initial (put (put r 12 w.dst) 13 vec))
    (dst : readLE m w.sp 8 = w.dst) (hdr : readLE m (w.sp + 8) 8 = vec)
    (opcode : r 19 = word op.toNat) (source : r 9 = src) (limit : r 23 = src + word n)
    (size : r 20 = word n) (length : r 21 = word n) (result : r 10 = fresh) :
    ArrivesWith mode ⟨base + 318, r, m⟩
      (Copied base vec src fresh w initial m op n) := by
  have diff : src ≠ src + word n := by
    have h := mt (Copy.ptr_eq src bound (Nat.zero_le n)).mp (Nat.ne_of_gt pos)
    simpa [word] using Ne.symm h
  have stack : r 2 = w.sp := held.1
  rv_block hm
  rw [source, limit, ite_eq_right (by simpa using diff), stack, dst, hdr, result, size]
  refine ⟨fun p h => (reload p h).1, fun p h => (reload p h).2, ?_⟩
  have run : ∀ (a : Nat → Word),
      HeldAt vec w initial a → a 19 = word op.toNat → a 20 = word n →
      a 21 = word n → a 22 = fresh → a 9 = src → a 15 = fresh → a 11 = fresh + word n →
      ArrivesWith mode ⟨base + 334, a, m⟩
        (Copied base vec src fresh w initial m op n) := by
    intro a keep code count saved pointer fromSrc toDst endDst
    have loop : ArrivesWith mode ⟨base + 334, a, m⟩ fun t =>
        t.pc = base + 350 ∧ Copy.Prefix m t.mem src fresh n n ∧
        t.regs 9 = src + word n ∧ t.regs 15 = fresh + word n ∧
        ∀ j, j ≠ 9 → j ≠ 15 → j ≠ 14 → t.regs j = a j := by
      cases mode with
      | none => exact copyGrowth hm safe apart bound pos fromSrc toDst endDst
      | some p =>
        exact checkedCopyGrowth hm safe apart bound pos (ex p rfl)
          (payload p rfl).1 (payload p rfl).2 fromSrc toDst endDst
    obtain ⟨⟨pc, t, out⟩, path, whereAt, copied, _, _, regs⟩ := loop
    dsimp only at whereAt copied regs
    refine ⟨_, path, whereAt, ?_, ?_, ?_, ?_, ?_, copied⟩
    · dsimp only
      simp (disch := decide) only [HeldAt, regs]
      exact keep
    · exact (regs 19 (by decide) (by decide) (by decide)).trans code
    · exact (regs 20 (by decide) (by decide) (by decide)).trans count
    · exact (regs 21 (by decide) (by decide) (by decide)).trans saved
    · exact (regs 22 (by decide) (by decide) (by decide)).trans pointer
  exact run _ held opcode size length rfl source rfl rfl

/-- The allocator's caller recovers the spills and copies the source
range to the new buffer. The old pointer has yet to be tested. -/
theorem afterAlloc (hm : Mapped base coreRV64GetOp m)
    (safe : DisjointRead fresh n base coreRV64GetOp.size)
    (apart : DisjointRead fresh n src n) (bound : n < 2 ^ 31) (pos : 0 < n)
    (held : HeldAt vec w initial (put (put r 12 w.dst) 13 vec))
    (dst : readLE m w.sp 8 = w.dst) (hdr : readLE m (w.sp + 8) 8 = vec)
    (opcode : r 19 = word op.toNat) (source : r 9 = src) (limit : r 23 = src + word n)
    (size : r 20 = word n) (length : r 21 = word n) (result : r 10 = fresh) :
    Arrives ⟨base + 318, r, m⟩
      (Copied base vec src fresh w initial m op n) :=
  afterAllocWithAccess (mode := none) hm (by simp [Need]) (by simp [Need]) (by simp [Need])
    safe apart bound pos held dst hdr opcode source limit size length result

end BtcLean.Impl.ISA.RV64.GetOp
