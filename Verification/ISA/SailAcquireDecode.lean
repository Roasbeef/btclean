import BtcLean.Impl.ISA.RV64.Acquire
import LeanRV64D

/-!
  # LR.D.AQ decode in the pinned Sail configuration

  Checked claims:
  * All register pairs decode with exactly one acquire and no release.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BtcLean.Impl.Btcd.RiscV

/-- Both instruction decoders read the same four pinned user-mode registers. -/
def config : (r : Register) → Option (RegisterType r)
  | .misa => some 0x800000000014112D#64
  | .cur_privilege => some Privilege.User
  | .menvcfg => some 0xA000000000000000#64
  | .senvcfg => some 0#64
  | _ => none

/-- Decode under the ordinary replay configuration without running any effects. -/
noncomputable def readOnly {α : Type} : SailM α → Option α
  | .pure x => some x
  | .impure (.ok (.regRead r)) k =>
    match config r with
    | some x => readOnly (k x)
    | none => none
  | _ => none

private noncomputable def decodesAcquire (rs rd : Nat) : Bool :=
  let w := BitVec.ofNat 32 (acquireWord rs rd)
  match readOnly (ext_decode w) with
  | some (.LOADRES (true, false, .Regidx a, 8, .Regidx d)) =>
    decide (a.toNat = rs ∧ d.toNat = rd)
  | _ => false

set_option maxRecDepth 8192 in
private theorem everyAcquire : (List.range 32).all (fun rs =>
    (List.range 32).all (fun rd => decodesAcquire rs rd)) = true := by
  -- Keep one row per kernel reduction, so all 1,024 decodes need
  -- no more working memory than the 32 destination alternatives.
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List Nat).all _ = true
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil, and_true]
  repeat' constructor
  all_goals decide +kernel

/-- The pinned decoder identifies the acquire bit, the doubleword
width and both register fields of every admitted load-reserved. -/
theorem decodeAcquire (rs rd : Nat) (src : rs < 32) (dst : rd < 32) :
    readOnly (ext_decode (BitVec.ofNat 32 (acquireWord rs rd))) =
      some (.LOADRES (true, false, .Regidx (BitVec.ofNat 5 rs), 8,
        .Regidx (BitVec.ofNat 5 rd))) := by
  have agree := List.all_eq_true.mp (List.all_eq_true.mp everyAcquire rs
    (List.mem_range.mpr src)) rd (List.mem_range.mpr dst)
  unfold decodesAcquire at agree
  dsimp only at agree
  split at agree
  · rename_i a d h
    obtain ⟨ha, hd⟩ := of_decide_eq_true agree
    rw [h, ← ha, ← hd]
    simp
  contradiction

end BtcLean.Impl.ISA.RV64.SailCheck
