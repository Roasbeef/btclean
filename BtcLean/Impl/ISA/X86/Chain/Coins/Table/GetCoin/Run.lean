import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Call

/-!
# The state while `GetCoin` copies the coin object on x86-64

The copy keeps the frame, the entry and the amount that it has stored.

Checked claims:

* `GiveRun.next`: one more step of the copy.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since Unused part_slice taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers that the copy keeps. -/
abbrev giveKept : List Nat := [3, 4, 5]

/-- The copy started in the memory `m`. The function itself started in the memory `m₀`. -/
structure GiveRun (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs value : Word)
    (c : Nat) (r : Nat → Word) (m₀ m : Memory) (x : Word) (u : Nat → Word) (heap : Memory) :
    Prop where
  /-- The registers and the frame. -/
  frame : GiveFrame p lib H fs r u m₀ heap
  /-- The entry. -/
  u5 : u 5 = x
  /-- What has changed. -/
  since : Since H [] (giveRanges r) c m heap
  /-- Only writable bytes have changed. -/
  still : Frozen (user p) m heap
  /-- The amount. -/
  amount : readLE heap (r 2) 8 = value

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs value x : Word}
  {r u q : Nat → Word} {m₀ m heap out : Memory}

/-- One more step of the copy. -/
theorem GiveRun.next {c k : Nat} {T : List (Word × Nat)} (call : GiveCall p H r m)
    (run : GiveRun p lib H fs value c r m₀ m x u heap) (step : Since H [] T k heap out)
    (still : Frozen (user p) heap out)
    (part : ∀ q ∈ T, (∃ b ∈ [(r 4 - 4192#64, 4112), (r 2 + 8#64, 40)], Part q b) ∨ Unused H m q)
    (df : Forward q) (kept : Keeps giveKept q u) :
    GiveRun p lib H fs value (c + k) r m₀ m x q out := by
  obtain ⟨stack, stackTaken, object, objectTaken, apart, -⟩ := call
  obtain ⟨frame, u5, since, same, amount⟩ := run
  have low : Part (r 2 + 8#64, 40) (r 2, 48) := part_slice (o := 8) (by omega)
  have head : Part (r 4 - 64#64, 72) (r 4 - 4200#64, 4208) := by region
  have copy {a : Word} {n : Nat} (own : H.Owned m a n) (one : Apart (r 4 - 4192#64, 4112) (a, n))
      (two : Apart (r 2 + 8#64, 40) (a, n)) : Copy heap out a a n := by
    refine step.copy (since.owned own) fun q mem => ?_
    rcases part q mem with ⟨b, inside, part⟩ | new
    · refine Apart.mono ?_ part
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact one
      · exact two
    · exact new.apart own
  refine ⟨frame.after still (copy (taken_part stackTaken head) (by region)
    ((apart.mono head).symm.mono low)) df (kept 4 (by decide)) (kept 3 (by decide)),
    (kept 5 (by decide)).trans u5,
    since.trans step (by simp) fun q mem => (part q mem).imp ?_ id, same.trans still,
    (read_copied (copy (a := r 2) (n := 8) (taken_part objectTaken (.head (by omega)))
      ((apart.mono (by region : Part (r 4 - 4192#64, 4112) (r 4 - 4200#64, 4208))).mono_right
        (.head (by omega))) (by region))).trans amount⟩
  rintro ⟨b, inside, part⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl
  · exact ⟨_, .head _, part⟩
  · exact ⟨_, .tail _ (.head _), part.trans low⟩

end BtcLean.Impl.ISA.X86.Chain
