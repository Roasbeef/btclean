import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.Setting

/-!
# The frame of the function that makes a bucket array of a coin cache on x86-64

`_M_allocate_buckets` saves three registers. It keeps the pool in R12 and the size of the array
in RBX.

Checked claims:

* `ArrayFrame.after`: the frame survives a step that leaves its 48 bytes alone.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since Unused copy_slice fixed_copy taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The frame. `n` is the number of buckets, `c` is the cost so far, and `S` are the ranges that
may have changed. -/
structure ArrayFrame (p : Permissions) (lib : Library) (H : Heap (UserData p)) (P fs : Word)
    (n : Nat) (S : List (Word × Nat)) (c : Nat) (r u : Nat → Word) (m heap : Memory) : Prop where
  /-- The setting of the program. -/
  setting : CoinSetting p lib H fs heap
  /-- The pool. -/
  u12 : u 12 = P
  /-- The size of the array. -/
  u3 : u 3 = BitVec.ofNat 64 (8 * n)
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 40#64
  /-- The registers that the function does not use. -/
  kept : Keeps [13, 14, 15] u r
  /-- The direction flag. -/
  df : Forward u
  /-- The return address. -/
  back : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The caller's register 12. -/
  s12 : readLE heap (r 4 - 8#64) 8 = r 12
  /-- The caller's register 5. -/
  s5 : readLE heap (r 4 - 16#64) 8 = r 5
  /-- The caller's register 3. -/
  s3 : readLE heap (r 4 - 24#64) 8 = r 3
  /-- The guard. -/
  sg : readLE heap (r 4 - 32#64) 8 = readLE heap (fs + 40#64) 8
  /-- Only the stack and the ranges `S` have changed. -/
  since : Since H [] ((r 4 - 4152#64, 4152) :: S) c m heap

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P fs : Word} {n : Nat}
  {S T : List (Word × Nat)} {c d : Nat} {r u w : Nat → Word} {m heap out : Memory}

/-- The frame after a step that leaves it alone. -/
theorem ArrayFrame.after (h : ArrayFrame p lib H P fs n S c r u m heap)
    (stack : H.Owned m (r 4 - 4152#64) 4160) (same : Frozen (user p) heap out)
    (step : Since H [] T d heap out) (off : ∀ q ∈ T, Apart q (r 4 - 40#64, 48))
    (inside : ∀ q ∈ T, (∃ c ∈ (r 4 - 4152#64, 4152) :: S, Part q c) ∨ Unused H m q)
    (kept : Keeps [3, 4, 12, 13, 14, 15] w u) (df : Forward w) :
    ArrayFrame p lib H P fs n S (c + d) r w m out := by
  obtain ⟨setting, u12, u3, u4, keep, -, back, s12, s5, s3, sg, since⟩ := h
  have own : H.Owned heap (r 4 - 40#64) 48 := since.owned (taken_part stack (by region))
  have copy := step.copy own off
  have guard := fixed_copy (p := user p) same setting.host.guardFixed
  have total := since.trans step (by simp) inside
  have start := fun _ : Unit => setting.frozen same
  have slot (k : Nat) (fit : k + 8 ≤ 48) :
      readLE out (r 4 - 40#64 + BitVec.ofNat 64 k) 8 =
        readLE heap (r 4 - 40#64 + BitVec.ofNat 64 k) 8 :=
    read_copied (copy_slice copy (o := k) (k := 8) fit)
  have at_ (k : Nat) (a : Word) (eq : r 4 - 40#64 + BitVec.ofNat 64 k = a) (fit : k + 8 ≤ 48) :
      readLE out a 8 = readLE heap a 8 := eq ▸ slot k fit
  refine ⟨start (), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, total⟩
  · exact (kept 12 (by decide)).trans u12
  · exact (kept 3 (by decide)).trans u3
  · exact (kept 4 (by decide)).trans u4
  · intro i mem
    exact (kept i (by revert mem; decide +revert)).trans (keep i mem)
  · exact df
  · exact (at_ 40 (r 4) (by bv_omega) (by omega)).trans back
  · exact (at_ 32 (r 4 - 8#64) (by bv_omega) (by omega)).trans s12
  · exact (at_ 24 (r 4 - 16#64) (by bv_omega) (by omega)).trans s5
  · exact (at_ 16 (r 4 - 24#64) (by bv_omega) (by omega)).trans s3
  · exact ((at_ 8 (r 4 - 32#64) (by bv_omega) (by omega)).trans sg).trans
      (read_copied (guard)).symm

end BtcLean.Impl.ISA.X86.Chain
