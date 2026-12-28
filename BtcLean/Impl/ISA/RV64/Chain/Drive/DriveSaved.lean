import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveReady
import BtcLean.Impl.ISA.RV64.Chain.Slices

/-!
  # The stack frame of `ActivateBestChain` of Core, and its calls

  The frame has 1008 bytes. At its high end are the saved registers and the stack guard. The loop
  keeps a few words at its low end.

  Checked claims:
  * `DriveSaved.copied`: the saved words stay when their bytes stay.
  * `drive_call`: the caller continues after a call of a function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open CoreSha (Back saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {σ : Type} {M : DriveModel σ}
  {cell f a : Word} {r q : Nat → Word} {m heap : Memory} {n : Nat}
  {gone extra : List (Word × Nat)} {s : σ} {post : σ → (Nat → Word) → Memory → Prop}
  {goal : State → Prop}

/-- The words at the high end of the frame: the registers of the caller and the stack guard. -/
structure DriveSaved (cell : Word) (r : Nat → Word) (m heap : Memory) : Prop where
  /-- The return address. -/
  ra : readLE heap (r 2 - 8#64) 8 = r 1
  /-- S0. -/
  s0 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- S1. -/
  s1 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- S2. -/
  s2 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- S3. -/
  s3 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- S4. -/
  s4 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- S5. -/
  s5 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- S6. -/
  s6 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- S7. -/
  s7 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- S8. -/
  s8 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- S9. -/
  s9 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- S10. -/
  s10 : readLE heap (r 2 - 96#64) 8 = r 26
  /-- S11. -/
  s11 : readLE heap (r 2 - 104#64) 8 = r 27
  /-- The stack guard. -/
  guard : readLE heap (r 2 - 120#64) 8 = readLE m cell 8

/-- The saved words stay when their bytes stay. -/
theorem DriveSaved.copied {next : Memory} (h : DriveSaved cell r m heap)
    (same : Copy heap next (r 2 - 120#64) (r 2 - 120#64) 120) : DriveSaved cell r m next := by
  have word (k : Nat) (le : k + 8 ≤ 120) (w : Word)
      (old : readLE heap (r 2 - 120#64 + BitVec.ofNat 64 k) 8 = w) :
      readLE next (r 2 - 120#64 + BitVec.ofNat 64 k) 8 = w :=
    (read_copied (copy_slice (o := k) (k := 8) same le)).trans old
  have at_ (k j : Nat) (h : k + j = 120) :
      r 2 - BitVec.ofNat 64 j = r 2 - 120#64 + BitVec.ofNat 64 k := by
    rw [show (120#64) = BitVec.ofNat 64 k + BitVec.ofNat 64 j from by
      rw [← BitVec.ofNat_add, h]]
    ring
  have keep (k j : Nat) (h : k + j = 120) (le : k + 8 ≤ 120) (w : Word)
      (old : readLE heap (r 2 - BitVec.ofNat 64 j) 8 = w) :
      readLE next (r 2 - BitVec.ofNat 64 j) 8 = w := by
    rw [at_ k j h] at old ⊢
    exact word k le w old
  exact ⟨keep 112 8 rfl (by omega) _ h.ra, keep 104 16 rfl (by omega) _ h.s0,
    keep 96 24 rfl (by omega) _ h.s1, keep 88 32 rfl (by omega) _ h.s2,
    keep 80 40 rfl (by omega) _ h.s3, keep 72 48 rfl (by omega) _ h.s4,
    keep 64 56 rfl (by omega) _ h.s5, keep 56 64 rfl (by omega) _ h.s6,
    keep 48 72 rfl (by omega) _ h.s7, keep 40 80 rfl (by omega) _ h.s8,
    keep 32 88 rfl (by omega) _ h.s9, keep 24 96 rfl (by omega) _ h.s10,
    keep 16 104 rfl (by omega) _ h.s11, keep 0 120 rfl (by omega) _ h.guard⟩

/-- A called function and the rest of its caller. A range in use that is apart from the stack of
the callee, the returned blocks, the further ranges and the node keeps its bytes. One that is apart
from the returned blocks and the node stays in use. -/
theorem drive_call (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (h : DriveDoes p lib H M s f r m gone extra post) (link : (r 1).toNat % 2 = 0)
    (k : ∀ q heap t, q 2 = r 2 → Keeps saved q r → Frozen p m heap →
      Grows H (M.parts s) (M.parts t) m →
      (∀ a n, H.Owned m a n →
        Outer ((r 2 - 2097152#64, 2097152) :: (gone ++ extra ++ M.parts s)) (a, n) →
        Copy m heap a a n) →
      (∀ a n, H.Owned m a n → Outer (gone ++ M.parts s) (a, n) → H.Owned heap a n) →
      post t q heap → Leads p lib ⟨r 1, q, heap⟩ goal) :
    Leads p lib ⟨f, r, m⟩ goal := by
  refine leads_handed (h link) keep fun q heap top saves keeps out _ => ?_
  obtain ⟨frozen, used, t, grows, post⟩ := out
  refine k q heap t top saves frozen grows (fun a n own gap i lt => ?_) (fun a n own gap i lt => ?_)
    post
  · exact keeps.byte own (fun q mem => (gap q mem).reads) lt
  · exact used _ (own i lt) (outside_iff.mpr fun q mem hit => gap q mem _ hit (hits_offset lt))

end BtcLean.Impl.ISA.RV64.Chain
