import BtcLean.Impl.ISA.RV64.Chain.HeldVector

/-!
  # A block of a function with some bytes on RV64

  The compiler can keep the pointers of a local vector in registers. Then only the block of the
  vector is in memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A block with `c` bytes at `b` that starts with `data`. The function has the stack `S`, and the
memory was `m` when it started. -/
structure HeldBlock (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (m : Memory)
    (spent : Nat) (data : List UInt8) (b : Word) (c : Nat) (heap : Memory) : Prop where
  /-- The block is not empty. -/
  some : 0 < c
  /-- The contents fit the block. -/
  fit : data.length ≤ c
  /-- The block is not too large. -/
  small : c ≤ largeLimit
  /-- It does not wrap around the address space. -/
  wrap : b.toNat + c < 2 ^ 64
  /-- The program may use the block. -/
  own : Owned p.readable p.writable 1 (b, c)
  /-- It is not at the null address. -/
  nonzero : b ≠ 0#64
  /-- The block is in use. -/
  live : H.block heap b c
  /-- The contents. -/
  text : Spells b data heap
  /-- The block was not in use at the start. -/
  fresh : Unused H m (b, c)
  /-- So far only the stack and new blocks have changed. -/
  since : Since H [] [S] spent m heap
  /-- Fixed bytes have their old values. -/
  same : Frozen p m heap

variable {p : Permissions} {H : Heap (Data p)} {vec b : Word} {c spent : Nat}
  {S : Word × Nat} {bytes : List UInt8} {m heap fin : Memory}

/-- The block of a vector. -/
theorem HeldVector.block (h : HeldVector p H S vec m spent bytes b c heap) (some : 0 < c) :
    HeldBlock p H S m spent bytes b c heap := by
  obtain ⟨⟨_, _, _, fit, small, wrap, own, live, text⟩, fresh, since, same⟩ := h
  rcases live with ⟨none, _⟩ | ⟨_, nonzero, live⟩
  · omega
  · exact ⟨some, fit, small, wrap, own, nonzero, live, text, fresh, since, same⟩

/-- The function writes to its stack. -/
theorem HeldBlock.stack (h : HeldBlock p H S m spent bytes b c heap) (taken : H.Owned m S.1 S.2)
    {R : List (Word × Nat)} (stores : Changes R heap fin) (inner : ∀ q ∈ R, Part q S)
    (still : Frozen p heap fin) : HeldBlock p H S m spent bytes b c fin := by
  have step : Since H [] R 0 heap fin := .changes stores fun q mem =>
    taken_part (h.since.owned taken) (inner q mem)
  exact { h with
    live := step.blocks _ _ h.some h.nonzero h.live (by simp)
    text := h.text.copied (changes_copy stores fun q mem =>
      ((h.fresh.apart taken).mono (.head h.fit)).symm.mono (inner q mem))
    since := h.since.trans (d := 0) step (by simp) fun q mem => .inl ⟨S, by simp, inner q mem⟩
    same := h.same.trans still }

end BtcLean.Impl.ISA.RV64.Chain
