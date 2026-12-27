import BtcLean.Impl.ISA.X86.ModelCaller
import BtcLean.Impl.ISA.X86.ModelReplies
import BtcLean.Impl.ISA.X86.OpCheckSigReached

/-!
  # The regions in use during the example run

  Checked claims:
  * The engine, both script headers, the stacks and all frames are in use, and
    the program inputs are.
  * So the runtime keeps everything that Execute and the opcode read again.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (area Shared)

variable {k d depth n : Nat} {a x : Word} {m : Memory}

/-- The bytes of the stack are always in use. -/
theorem busy_stack (low : 0x7a0000000000 ≤ a.toNat) (high : a.toNat + n ≤ 2 ^ 64) :
    Span (Busy k) a n :=
  interval high fun x lo hi => ⟨.inr (by omega), fun mine => by have := records mine; omega⟩

/-- The first `k` words of the arena are in use. -/
theorem busy_arena (low : 0x4000000 ≤ a.toNat) (high : a.toNat + n ≤ 0x4000000 + 8 * k)
    (few : k ≤ 0xf1fff800000) : Span (Busy k) a n :=
  interval (by omega) fun x lo hi => ⟨.inl (by omega), fun mine => by
    have := records mine
    omega⟩

/-- A slot of the main stack is in use. -/
theorem busy_slot (many : 6070 ≤ k) (few : k ≤ 0xf1fff800000) (small : d < 1003) :
    Span (Busy k) (StackPush.slot (spot 61) d) 24 := by
  have at_ : (StackPush.slot (spot 61) d).toNat = 0x4000000 + 8 * 61 + 24 * d := by
    rw [StackPush.slot, BitVec.toNat_add, spot_nat (by decide), word, BitVec.toNat_ofNat]
    omega
  exact busy_arena (by omega) (by omega) few

/-- What a runtime call in Execute must keep is in use. -/
theorem drop_live (many : 6070 ≤ k) (few : k ≤ 0xf1fff800000) (small : d < 1003) :
    DropLive live (Busy k) old (spot 0) (StackPush.slot (spot 61) d) where
  original x alive := by
    obtain ⟨place, free⟩ := busy_live alive
    exact ⟨by omega, free⟩
  link := busy_stack (by decide) (by decide)
  stack := busy_stack (by decide) (by decide)
  engine := busy_arena (by decide) (by
    rw [spot_nat (by decide)]
    omega) few
  item := busy_slot many few small

/-- The regions at the switch to the locking script. -/
theorem switch_live (few : 6070 ≤ k) (small : k ≤ 0xf1fff800000) :
    SwitchLive live (Busy k) old (spot 0) (spot 55) (spot 61) := by
  have first := drop_live (d := 0) few small (by decide)
  rw [show StackPush.slot (spot 61) 0 = spot 61 by decide] at first
  exact ⟨first, busy_stack (by decide) (by decide), busy_arena (by decide) (by
    rw [spot_nat (by decide)]
    omega) small⟩

/-- The stack area of the opcode. -/
theorem area_held (small : depth ≤ 2 ^ 40) :
    StackArea.Held permissions arena.heap (area old depth) := by
  have at_ : (area old depth).sp.toNat = 0x7cfffffffed0 := by
    change (child old - 72).toNat = _
    decide
  have base : ((area old depth).sp - word depth).toNat = 0x7cfffffffed0 - depth := by
    rw [BitVec.toNat_sub, at_, word, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, interval ?_ fun x lo hi => ?_, interval ?_ fun x lo hi => ?_, fun x mine => ?_⟩
  · change 0x7a0000000000 + depth ≤ _
    omega
  · change ((area old depth).sp - word depth).toNat + (depth + 48) ≤ _
    omega
  · change ((area old depth).sp - word depth).toNat ≤ _ at lo
    change _ < ((area old depth).sp - word depth).toNat + (depth + 48) at hi
    exact ⟨by omega, by omega⟩
  · change ((area old depth).sp - word depth).toNat + (depth + 48) ≤ _
    omega
  · change ((area old depth).sp - word depth).toNat ≤ _ at lo
    change _ < ((area old depth).sp - word depth).toNat + (depth + 48) at hi
    change 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
    omega
  have := records mine
  change depth + 48 ≤ (x - ((area old depth).sp - word depth)).toNat
  rw [BitVec.toNat_sub, base]
  omega

/-- A byte in use outside the stack area is spared. -/
theorem spared (small : depth ≤ 2 ^ 40) (busy : Busy (arena.used m) x)
    (off : x.toNat < 0x7a0000000000 ∨ 0x7cffffffff00 ≤ x.toNat) :
    (area old depth).Spared arena.heap m x := by
  have at_ : (area old depth).sp.toNat = 0x7cfffffffed0 := by
    change (child old - 72).toNat = _
    decide
  have base : ((area old depth).sp - word depth).toNat = 0x7cfffffffed0 - depth := by
    rw [BitVec.toNat_sub, at_, word, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, busy.1, busy.2, ?_⟩
  · change depth + 48 ≤ (x - ((area old depth).sp - word depth)).toNat
    have := x.isLt
    rw [BitVec.toNat_sub, base]
    omega
  change x.toNat < 0x7a0000000000 ∨ (area old depth).sp.toNat ≤ x.toNat
  omega

/-- The runtime accounts for the memory of the callers. -/
theorem shared (small : depth ≤ 2 ^ 40) (many : 6070 ≤ arena.used m) :
    Shared arena.heap depth live old (spot 0) (spot 55) (spot 61) m := by
  have few : arena.used m ≤ 0xf1fff800000 := min_le_left _ _
  have high {b : Word} {n : Nat} (low : 0x7a0000000000 ≤ b.toNat) (fits : b.toNat + n ≤ 2 ^ 64) :
      Span (Busy (arena.used m)) b n := busy_stack low fits
  have object {j n : Nat} (fits : 8 * j + n ≤ 8 * 6070) (le : j ≤ 0xf1fff800000) :
      Span ((area old depth).Spared arena.heap m) (spot j) n := by
    have at_ := spot_nat le
    refine interval (by omega) fun x lo hi => spared small ?_ (.inl (by omega))
    have busy := (busy_arena (a := x) (n := 1) (by omega) (by omega) few).2 0 (by decide)
    simpa using busy
  have at_ : (area old depth).sp.toNat = 0x7cfffffffed0 := by
    change (child old - 72).toNat = _
    decide
  refine ⟨⟨interval ?_ fun x lo hi => ⟨.inr ?_, fun mine => ?_, .inr lo⟩, fun x lo _ => .inr ?_⟩,
    (high (by decide) (by decide)).mono fun _ h => h.1,
    interval (by decide) fun x lo hi => spared small ?_ (.inr ?_), fun b n alive away => ?_,
    object (by decide) (by decide), object (by decide) (by decide), object (by decide) (by decide)⟩
  · change _ + 48 ≤ _
    omega
  · change 0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤ x.toNat
    omega
  · have := records mine
    omega
  · change 0x7a0000000000 ≤ x.toNat at lo
    change 0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤ x.toNat
    omega
  · have busy := (high (b := x) (n := 1) (by
      have : (child old + 32).toNat = 0x7cffffffff38 := by decide
      omega) (by omega)).2 0 (by decide)
    simpa using busy
  · have : (child old + 32).toNat = 0x7cffffffff38 := by decide
    omega
  refine ⟨alive.1, fun j hj => spared small ?_ (.inl ?_)⟩
  · obtain ⟨place, free⟩ := busy_live (alive.2 j hj)
    exact ⟨by omega, free⟩
  have := live_low alive away j hj
  omega

end BtcLean.Impl.ISA.X86.Model
