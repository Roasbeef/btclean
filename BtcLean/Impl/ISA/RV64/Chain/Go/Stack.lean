import BtcLean.Impl.ISA.RV64.Chain.Go.World

/-!
  # The stack below a Go function

  Every Go function compares its stack pointer with a bound in the goroutine
  and grows the stack if there is not enough of it. The proofs assume enough
  stack from the start.

  Checked claims:
  * The unused stack can be read and written.
  * A frame leaves less stack.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- There are `depth` unused bytes of stack below `sp`. -/
structure Stack (G : Program) (S : Given) (sp : Word) (depth : Nat) : Prop where
  /-- They are on the stack of the goroutine. -/
  low : G.heap.floor + depth ≤ sp.toNat
  /-- The stack pointer is on it, too. -/
  high : sp.toNat ≤ G.top
  /-- The stack pointer is a multiple of eight. -/
  aligned : sp.toNat % 8 = 0
  /-- The function does not grow the stack. -/
  bound : (readLE S.start (G.thread + 16#64) 8).toNat + depth ≤ sp.toNat

variable {G : Program} {S : Given} {sp a x : Word} {depth d n : Nat}

/-- The address of a frame of `n` bytes. -/
theorem frame_nat (h : n ≤ sp.toNat) : (sp - BitVec.ofNat 64 n).toNat = sp.toNat - n := by
  have := sp.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The addresses of a range below the stack pointer. -/
theorem frame_hits (h : n ≤ sp.toNat) (hit : Hits (sp - BitVec.ofNat 64 n, n) x) :
    sp.toNat - n ≤ x.toNat ∧ x.toNat < sp.toNat := by
  have hit : (x - (sp - BitVec.ofNat 64 n)).toNat < n := hit
  have := sp.isLt
  have := x.isLt
  rw [BitVec.toNat_sub, frame_nat h] at hit
  omega

/-- The stack below a frame of `n` bytes. -/
theorem Stack.below (h : Stack G S sp depth) (split : d + n ≤ depth) (even : n % 8 = 0) :
    Stack G S (sp - BitVec.ofNat 64 n) d := by
  have := h.low
  have := h.high
  have := h.aligned
  have := h.bound
  have eq := frame_nat (sp := sp) (n := n) (by omega)
  constructor <;> omega

/-- Less stack. -/
theorem Stack.less (h : Stack G S sp depth) (le : d ≤ depth) : Stack G S sp d := by
  have := h.low
  have := h.bound
  exact ⟨by omega, h.high, h.aligned, by omega⟩

/-- A frame can be read and written. -/
theorem Stack.owned (h : Stack G S sp depth) (fit : n ≤ depth) (even : n % 8 = 0) :
    Owned G.p.readable G.p.writable 8 (sp - BitVec.ofNat 64 n, n) := by
  have low := h.low
  have high := h.high
  have := h.aligned
  have := G.top_le
  have eq := frame_nat (sp := sp) (n := n) (by omega)
  have use (i : Nat) (lt : i < n) := G.stack (sp - BitVec.ofNat 64 n + BitVec.ofNat 64 i)
    (by have := (frame_hits (by omega) (hits_offset (a := sp - BitVec.ofNat 64 n) lt)).1
        rw [Tokenizer.word] at this; omega)
    (by have := (frame_hits (by omega) (hits_offset (a := sp - BitVec.ofNat 64 n) lt)).2
        rw [Tokenizer.word] at this; omega)
  have fits : (sp - BitVec.ofNat 64 n).toNat + n ≤ 2 ^ 64 := by omega
  exact ⟨⟨by dsimp only; omega, fits, fun i lt => (use i lt).1⟩, fits, fun i lt => (use i lt).2⟩

/-- The bound lies below the stack pointer. -/
theorem Stack.bound_lt (h : Stack G S sp depth) (lt : 0 < depth) :
    (readLE S.start (G.thread + 16#64) 8).toNat < sp.toNat := by
  have := h.bound
  omega

/-- The bound lies `n` bytes below the stack pointer. A function with a large
frame checks this. -/
theorem Stack.bound_below (h : Stack G S sp depth) {e : Nat}
    (at_ : Nat.beq ((e + n) % 2 ^ 64) 0 = true) (lt : n < depth) :
    (readLE S.start (G.thread + 16#64) 8).toNat < (sp + BitVec.ofNat 64 e).toNat := by
  have at_ := Nat.eq_of_beq_eq_true at_
  have := h.bound
  have := sp.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.Go
