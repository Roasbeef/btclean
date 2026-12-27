import BtcLean.Impl.ISA.RV64.Chain.Go.Now

/-!
  # The result of a script builder of btcd

  A function that appends to the script writes to the old array or to a new one.

  Checked claims:
  * `Fresh.later`: a new range that is still in use is still a new range.
  * `Now.fresh`: a range that is new for a call is new for the caller.
  * `Built.start`: the result of a call is a result for the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {m m' heap heap' : Memory} {old : List (Word × Nat)} {r s : Word × Nat}
  {sp : Word}

/-- A new range that is still in use is still a new range. -/
theorem Fresh.later (fresh : Fresh G m heap old r) (held : Held G sp heap' s) (part : Part r s) :
    Fresh G m heap' old r := fun x hit =>
  have h := fresh x hit
  ⟨h.1, h.2.1, (held x (part x hit)).live, h.2.2.2⟩

/-- A range that is new for a call is new for the caller. -/
theorem Now.fresh {S : Given} {A : Activation} {depth k : Nat} {w l n : List (Word × Nat)}
    (now : Now G S A sp depth w l n k m) (stores : Changes w m m') (new : Fresh G m' heap old r) :
    Fresh G A.mem heap old r := fun x hit =>
  have h := new x hit
  ⟨h.1, h.2.1, h.2.2.1, fun live => h.2.2.2 (by
    rw [live_same now.able stores]
    exact now.live x live)⟩

/-- The builder at `b` had an empty script in the array `old`. A function that started
in `m` has written this script. It lies at `d`. -/
structure Built (G : Program) (m heap : Memory) (b : Word) (old : Word × Nat) (d : Word) (n : Nat)
    (script : List UInt8) : Prop where
  /-- The array is the old one or a new one. -/
  fresh : Fresh G m heap [old] (d, n)
  /-- The program may write it. -/
  owned : Owned G.p.readable G.p.writable 1 (d, n)
  /-- The pointer to the script. -/
  data : readLE heap b 8 = d
  /-- Its length. -/
  len : readLE heap (b + 8#64) 8 = BitVec.ofNat 64 n
  /-- There is no error. -/
  fine : readLE heap (b + 24#64) 8 = 0#64
  /-- The script. -/
  text : Symbolic.Bytes heap d script

/-- The result of a call is a result for the caller. -/
theorem Built.start {S : Given} {A : Activation} {depth k n : Nat} {w l l' : List (Word × Nat)}
    {b d : Word} {o : Word × Nat} {script : List UInt8} (now : Now G S A sp depth w l l' k m)
    (stores : Changes w m m') (h : Built G m' heap b o d n script) :
    Built G A.mem heap b o d n script := { h with fresh := now.fresh stores h.fresh }

end BtcLean.Impl.ISA.RV64.Go
