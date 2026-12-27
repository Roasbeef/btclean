import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheWork
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.Setting

/-!
# The frame of the function that enlarges the table of a coin cache on x86-64

`_M_rehash` saves six registers. It keeps the table in RBX, and it holds the addresses of the
pointer to the first entry and of the word for a single bucket on the stack.

Checked claims:

* `RehashFrame.after`: the frame survives a step that leaves its 96 bytes alone.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since Unused copy_slice fixed_copy taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The frame. `c` is the cost so far, and `S` are the ranges that may have changed. -/
structure RehashFrame (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (S : List (Word × Nat)) (c : Nat) (r u : Nat → Word) (m heap : Memory) : Prop where
  /-- The setting of the program. -/
  setting : CoinSetting p lib H fs heap
  /-- The table. -/
  u3 : u 3 = v + 368#64
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 88#64
  /-- The direction flag. -/
  df : Forward u
  /-- The return address. -/
  back : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The caller's register 15. -/
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  /-- The caller's register 14. -/
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  /-- The caller's register 13. -/
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  /-- The caller's register 12. -/
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  /-- The caller's register 5. -/
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  /-- The caller's register 3. -/
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  /-- The guard. -/
  sg : readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8
  /-- The address of the pointer to the first entry. -/
  head : readLE heap (r 4 - 88#64) 8 = v + 408#64
  /-- The address of the word for a single bucket. -/
  single : readLE heap (r 4 - 80#64) 8 = v + 440#64
  /-- Only the stack and the ranges `S` have changed. -/
  since : Since H [] ((r 4 - 4248#64, 4248) :: S) c m heap

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs v : Word}
  {S T : List (Word × Nat)} {c d : Nat} {r u w : Nat → Word} {m heap out : Memory}

/-- The frame after a step that leaves it alone. -/
theorem RehashFrame.after (h : RehashFrame p lib H fs v S c r u m heap)
    (stack : H.Owned m (r 4 - 4248#64) 4256) (same : Frozen (user p) heap out)
    (step : Since H [] T d heap out) (off : ∀ q ∈ T, Apart q (r 4 - 88#64, 96))
    (inside : ∀ q ∈ T, (∃ c ∈ (r 4 - 4248#64, 4248) :: S, Part q c) ∨ Unused H m q)
    (kept : Keeps [3, 4] w u) (df : Forward w) :
    RehashFrame p lib H fs v S (c + d) r w m out := by
  obtain ⟨setting, u3, u4, -, back, s15, s14, s13, s12, s5, s3, sg, head, single, since⟩ := h
  have own : H.Owned heap (r 4 - 88#64) 96 := since.owned (taken_part stack (by region))
  have copy := step.copy own off
  have guard := fixed_copy (p := user p) same setting.host.guardFixed
  have total := since.trans step (by simp) inside
  have start := fun _ : Unit => setting.frozen same
  have slot (k : Nat) (fit : k + 8 ≤ 96) :
      readLE out (r 4 - 88#64 + BitVec.ofNat 64 k) 8 =
        readLE heap (r 4 - 88#64 + BitVec.ofNat 64 k) 8 :=
    read_copied (copy_slice copy (o := k) (k := 8) fit)
  have at_ (k : Nat) (a : Word) (eq : r 4 - 88#64 + BitVec.ofNat 64 k = a) (fit : k + 8 ≤ 96) :
      readLE out a 8 = readLE heap a 8 := eq ▸ slot k fit
  refine ⟨start (), ?_, ?_, df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, total⟩
  · exact (kept 3 (by decide)).trans u3
  · exact (kept 4 (by decide)).trans u4
  · exact (at_ 88 (r 4) (by bv_omega) (by omega)).trans back
  · exact (at_ 80 (r 4 - 8#64) (by bv_omega) (by omega)).trans s15
  · exact (at_ 72 (r 4 - 16#64) (by bv_omega) (by omega)).trans s14
  · exact (at_ 64 (r 4 - 24#64) (by bv_omega) (by omega)).trans s13
  · exact (at_ 56 (r 4 - 32#64) (by bv_omega) (by omega)).trans s12
  · exact (at_ 48 (r 4 - 40#64) (by bv_omega) (by omega)).trans s5
  · exact (at_ 40 (r 4 - 48#64) (by bv_omega) (by omega)).trans s3
  · exact ((at_ 24 (r 4 - 64#64) (by bv_omega) (by omega)).trans sg).trans
      (read_copied (guard)).symm
  · exact (at_ 0 (r 4 - 88#64) (by bv_omega) (by omega)).trans head
  · exact (at_ 8 (r 4 - 80#64) (by bv_omega) (by omega)).trans single

end BtcLean.Impl.ISA.X86.Chain
