import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheHolds
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.Setting

/-!
# The frame of `FetchCoin` on x86-64

The function saves six registers of its caller and a copy of the guard.

Checked claims:

* `FetchFrame.after`: the frame stays if its bytes and the stack pointer stay.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (copy_slice fixed_copy)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The frame of the function: the return address, the caller's registers and the guard. The
arguments of the call were in the registers `r`, and the memory was `m`. -/
structure FetchFrame (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word)
    (r u : Nat → Word) (m heap : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H fs heap
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 104#64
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
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {r u q : Nat → Word}
  {m heap out : Memory}

/-- The frame stays if its bytes and the stack pointer stay. -/
theorem FetchFrame.after (h : FetchFrame p lib H fs r u m heap) (same : Frozen (user p) heap out)
    (copy : Copy heap out (r 4 - 64#64) (r 4 - 64#64) 72) (df : Forward q) (top : q 4 = u 4) :
    FetchFrame p lib H fs r q m out := by
  have word : ∀ o : Nat, o + 8 ≤ 72 → readLE out (r 4 - 64#64 + BitVec.ofNat 64 o) 8 =
      readLE heap (r 4 - 64#64 + BitVec.ofNat 64 o) 8 := fun o fit =>
    read_copied (copy_slice copy (o := o) (k := 8) fit)
  have at_ : ∀ o d : Nat, d + o = 64 → r 4 - 64#64 + BitVec.ofNat 64 o = r 4 - BitVec.ofNat 64 d :=
    fun o d sum => by
      rw [show (64#64 : Word) = BitVec.ofNat 64 d + BitVec.ofNat 64 o by
        rw [← BitVec.ofNat_add, sum]]
      generalize BitVec.ofNat 64 o = x
      generalize BitVec.ofNat 64 d = y
      bv_omega
  have save : ∀ o d : Nat, o + 8 ≤ 72 → d + o = 64 →
      readLE out (r 4 - BitVec.ofNat 64 d) 8 = readLE heap (r 4 - BitVec.ofNat 64 d) 8 :=
    fun o d fit sum => at_ o d sum ▸ word o fit
  have top' : readLE out (r 4) 8 = readLE heap (r 4) 8 := by
    have := word 64 (by omega)
    rwa [show r 4 - 64#64 + BitVec.ofNat 64 64 = r 4 from BitVec.sub_add_cancel _ _] at this
  have guard : readLE out (fs + 40#64) 8 = readLE heap (fs + 40#64) 8 :=
    read_copied (fixed_copy (p := user p) same h.setting.host.guardFixed)
  exact ⟨h.setting.frozen same, df, top.trans h.u4, top'.trans h.back,
    (save 56 8 (by omega) rfl).trans h.s15, (save 48 16 (by omega) rfl).trans h.s14,
    (save 40 24 (by omega) rfl).trans h.s13, (save 32 32 (by omega) rfl).trans h.s12,
    (save 24 40 (by omega) rfl).trans h.s5, (save 16 48 (by omega) rfl).trans h.s3,
    (save 0 64 (by omega) rfl).trans (h.sg.trans guard.symm)⟩

end BtcLean.Impl.ISA.X86.Chain
