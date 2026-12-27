import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.PushGrown

/-!
  # The bytes of the height in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `digits`: the loop appends the bytes of a number, lowest byte first.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script.ScriptNum (magnitudeBytes)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u v : Nat → Word} {cell b : Word} {n cap : Nat} {bytes : List UInt8} {post : State → Prop}

/-- The number without its low byte. -/
theorem shift_eight {k : Nat} (small : k < 2 ^ 64) :
    BitVec.ofNat 64 k >>> 8 = BitVec.ofNat 64 (k / 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 65536 in
/-- The function drops the low byte. -/
theorem nextByte {k : Nat} (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (now : Numeral p lib H cell n r v m bytes b cap u heap) (u22 : u 22 = BitVec.ofNat 64 k)
    (small : k < 2 ^ 64)
    (stop : ∀ u, k / 256 = 0 → Numeral p lib H cell n r v m bytes b cap u heap → u 22 = 0#64 →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1384#64, u, heap⟩ post)
    (go : ∀ u, k / 256 ≠ 0 → Numeral p lib H cell n r v m bytes b cap u heap →
      u 22 = BitVec.ofNat 64 (k / 256) → u 23 = b + BitVec.ofNat 64 cap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1092#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1082#64, u, heap⟩ post := by
  have ⟨host, code, held, few, limit, script, u2, u8, u25, kept⟩ := now
  have edge : readLE heap (r 2 - 704#64) 8 = b + BitVec.ofNat 64 cap := by
    rw [← held.vector.edge]
    congr 1
    bv_omega
  have code' := code .contextualCheckBlock
  have shift := shift_eight small
  rv_run code' 1384 1092
  rw [shift]
  refine leads_branch (fun zero => ?_) fun some => ?_
  · refine stop _ (ofNat_zero (by omega) zero) ⟨host, code, held, few, limit, script, ?_, ?_, ?_,
      ?_⟩ ?_
    case refine_4 => rv_keeps
    case refine_5 => rv_fact; exact zero
    all_goals rv_fact
  · rv_run code' 1092
    refine go _ (fun zero => some (by rw [zero])) ⟨host, code, held, few, limit, script, ?_, ?_, ?_,
      ?_⟩ ?_ ?_
    case refine_4 => rv_keeps
    all_goals rv_fact

/-- The loop over the bytes of a number. -/
theorem digits (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (cover : lib.Covers (heapLibrary H))
    (moves : lib.Covers (moveLibrary p)) (space : ∃ j, H.room m (j + 5)) (k : Nat) (some : k ≠ 0)
    (small : k < 2 ^ 64) (few : bytes.length + (magnitudeBytes k).length ≤ 5)
    (now : Numeral p lib H cell n r v m bytes b cap u heap) (u22 : u 22 = BitVec.ofNat 64 k)
    (u23 : u 23 = b + BitVec.ofNat 64 cap)
    (next : ∀ u heap b cap, Numeral p lib H cell n r v m (bytes ++ magnitudeBytes k) b cap u heap →
      u 22 = 0#64 →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1384#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1092#64, u, heap⟩ post := by
  induction k using Nat.strong_induction_on generalizing u heap b cap bytes with
  | _ k ih =>
  have split := Script.ScriptNum.magnitudeBytes_of_ne_zero some
  rw [split] at few next
  rw [List.length_cons] at few
  obtain ⟨j, space'⟩ := space
  have one : ∃ j, H.room m (j + (bytes.length + 1)) := ⟨j, room_fewer (n := 4 - bytes.length) (by
    rwa [show j + (bytes.length + 1) + (4 - bytes.length) = j + 5 from by omega])⟩
  refine pushByte stack stackTaken cover moves one now (by omega) u22 u23
    fun u heap b cap now u22 => nextByte stack now u22 small
      (fun u zero now u22 => ?_) fun u more now u22 u23 => ?_
  · refine next u heap b cap ?_ u22
    rwa [zero, Script.ScriptNum.magnitudeBytes_zero]
  · refine ih (k / 256) (by omega) more (by omega) (by simp; omega) now u22 u23
      fun u heap b cap now u22 => next u heap b cap ?_ u22
    rwa [List.append_assoc] at now

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
