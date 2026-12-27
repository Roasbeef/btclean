import BtcLean.Impl.ISA.X86.Chain.Coins.Table.Setting

/-!
# The frame of `SpendCoin` on x86-64

The function saves four registers of its caller and a copy of the guard. It keeps the cache and
the caller's object in registers that a call does not change.

Checked claims:

* `SpendFrame.after`: the frame stays if its bytes and those registers stay.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (copy_slice fixed_copy)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The frame of the function. The arguments of the call were in the registers `r`, and the memory
was `m`. -/
structure SpendFrame (p : Permissions) (lib : Library) (H : Heap (UserData p)) (v fs : Word)
    (r u : Nat → Word) (m heap : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H fs heap
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 56#64
  /-- The object of the caller. -/
  u5 : u 5 = r 2
  /-- The cache. -/
  u12 : u 12 = v
  /-- The caller's register 14. -/
  u14 : u 14 = r 14
  /-- The caller's register 15. -/
  u15 : u 15 = r 15
  /-- The return address. -/
  back : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The caller's register 13. -/
  s13 : readLE heap (r 4 - 8#64) 8 = r 13
  /-- The caller's register 12. -/
  s12 : readLE heap (r 4 - 16#64) 8 = r 12
  /-- The caller's register 5. -/
  s5 : readLE heap (r 4 - 24#64) 8 = r 5
  /-- The caller's register 3. -/
  s3 : readLE heap (r 4 - 32#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 48#64) 8 = readLE heap (fs + 40#64) 8

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word}
  {r u q : Nat → Word} {m heap out : Memory}

/-- The frame stays if its bytes and the registers that hold its values stay. -/
theorem SpendFrame.after (h : SpendFrame p lib H v fs r u m heap) (same : Frozen (user p) heap out)
    (copy : Copy heap out (r 4 - 48#64) (r 4 - 48#64) 56) (df : Forward q) (q4 : q 4 = u 4)
    (q5 : q 5 = u 5) (q12 : q 12 = u 12) (q14 : q 14 = u 14) (q15 : q 15 = u 15) :
    SpendFrame p lib H v fs r q m out := by
  have word : ∀ o : Nat, o + 8 ≤ 56 → readLE out (r 4 - 48#64 + BitVec.ofNat 64 o) 8 =
      readLE heap (r 4 - 48#64 + BitVec.ofNat 64 o) 8 := fun o fit =>
    read_copied (copy_slice copy (o := o) (k := 8) fit)
  have at_ : ∀ o d : Nat, d + o = 48 → r 4 - 48#64 + BitVec.ofNat 64 o = r 4 - BitVec.ofNat 64 d :=
    fun o d sum => by
      rw [show (48#64 : Word) = BitVec.ofNat 64 d + BitVec.ofNat 64 o by
        rw [← BitVec.ofNat_add, sum]]
      generalize BitVec.ofNat 64 o = x
      generalize BitVec.ofNat 64 d = y
      bv_omega
  have save : ∀ o d : Nat, o + 8 ≤ 56 → d + o = 48 →
      readLE out (r 4 - BitVec.ofNat 64 d) 8 = readLE heap (r 4 - BitVec.ofNat 64 d) 8 :=
    fun o d fit sum => at_ o d sum ▸ word o fit
  have top' : readLE out (r 4) 8 = readLE heap (r 4) 8 := by
    have := word 48 (by omega)
    rwa [show r 4 - 48#64 + BitVec.ofNat 64 48 = r 4 from BitVec.sub_add_cancel _ _] at this
  have guard : readLE out (fs + 40#64) 8 = readLE heap (fs + 40#64) 8 :=
    read_copied (fixed_copy (p := user p) same h.setting.host.guardFixed)
  exact ⟨h.setting.frozen same, df, q4.trans h.u4, q5.trans h.u5, q12.trans h.u12,
    q14.trans h.u14, q15.trans h.u15, top'.trans h.back,
    (save 40 8 (by omega) rfl).trans h.s13, (save 32 16 (by omega) rfl).trans h.s12,
    (save 24 24 (by omega) rfl).trans h.s5, (save 16 32 (by omega) rfl).trans h.s3,
    (save 0 48 (by omega) rfl).trans (h.sg.trans guard.symm)⟩

end BtcLean.Impl.ISA.X86.Chain
