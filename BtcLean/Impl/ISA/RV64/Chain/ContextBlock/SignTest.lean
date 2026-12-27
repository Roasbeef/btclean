import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.HeightBytes
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Spelled

/-!
  # The sign byte of the height in ContextualCheckBlock of Core on RV64

  The top bit of the last byte is the sign. When the height uses this bit, the function appends a
  zero byte.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u v : Nat → Word} {cell b : Word} {n cap : Nat} {bytes low : List UInt8} {top : UInt8}
  {post : State → Prop}

/-- The sign test of the last byte. -/
theorem sign_byte (x : UInt8) :
    (((x.toBitVec.setWidth 64).setWidth 32 <<< 24).sshiftRight 24 |>.signExtend 64).toInt < 0 ↔
      128 ≤ x.toNat := by
  have small := x.toNat_lt
  have eq : (x.toBitVec.setWidth 64).setWidth 32 = BitVec.ofNat 32 x.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [eq, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_sshiftRight,
    BitVec.toInt_eq_toNat_bmod, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Int.shiftRight_eq_div_pow]
  rw [Int.bmod_def]
  split <;> omega

set_option maxRecDepth 65536 in
/-- The function tests the last byte. -/
theorem signTest (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (height : n < 2 ^ 31)
    (now : Numeral p lib H cell n r v m (low ++ [top]) b cap u heap)
    (u22 : u 22 = 0#64) (done : ∀ u heap, top.toNat < 128 →
      Spelled p lib H cell r v m (low.length + 1) (low ++ [top]) b cap u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1410#64, u, heap⟩ post)
    (more : ∀ u heap, 128 ≤ top.toNat →
      Spelled p lib H cell r v m (low.length + 1) (low ++ [top]) b cap u heap → u 24 = 0#64 →
      u 15 = b + BitVec.ofNat 64 cap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1988#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1384#64, u, heap⟩ post := by
  have ⟨host, code, held, few, limit, script, u2, u8, u25, kept⟩ := now
  have ⟨vector, fresh, since, same⟩ := held
  have ⟨first, last, edge, fit, small, wrap, own, live, text⟩ := vector
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have code' := code .contextualCheckBlock
  rw [List.length_append, List.length_singleton] at fit u25
  have place : Shown p.readable 1 (b + BitVec.ofNat 64 low.length, 1) :=
    shown_slice own.toShown (by omega)
  have back : b + BitVec.ofNat 64 (low.length + 1) - 1#64 = b + BitVec.ofNat 64 low.length := by
    bv_omega
  have byte : readLE heap (b + BitVec.ofNat 64 low.length) 1 = top.toBitVec.setWidth 64 := by
    rw [Btcd.RiscV.readByte, text low.length (by simp)]
    simp
  have old : Later p heap heap := .refl
  have flat : BitVec.ofNat 64 n >>> 56 = 0#64 := by
    clear * - height
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    change _ = 0
    omega
  have whole := taken_part stackTaken (show Part (r 2 - 17488#64, 17368) _ by region)
  have block := now.held.block (by omega)
  have part : Part (r 2 - 792#64, 8) (room r) := by region
  rw [List.length_append, List.length_singleton] at block
  rv_run code'
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have high := (sign_byte top).mp yes
    rv_run code' 1988
    refine leads_pause (known := fun fin => Changes [(r 2 - 792#64, 8)] heap fin ∧
      Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p heap fin ∧
      readLE fin (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap ∧ readLE fin (r 2 - 476#64) 4 = 0#64)
      ⟨by region, by assumption, by assumption, by assumption, by rv_fact, by rv_fact⟩ ?_
    rintro fin ⟨stores, host, code, old, edge, script⟩
    refine more _ fin high ⟨host, code, block.stack whole stores (by simpa using part) old, edge,
      script, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
    case refine_5 => rv_keeps
    case refine_3 => rw [List.length_append, List.length_singleton]; rv_fact
    case refine_6 => rv_fact; rw [flat]; rfl
    all_goals rv_fact
  · have high : top.toNat < 128 := by
      have := mt (sign_byte top).mpr no
      omega
    have plus : (BitVec.ofNat 64 n).toInt = n := toInt_small (by omega)
    rv_run code' 1410
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    rv_run code' 1410
    refine leads_pause (known := fun fin => Changes [(r 2 - 792#64, 8)] heap fin ∧
      Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p heap fin ∧
      readLE fin (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap ∧ readLE fin (r 2 - 476#64) 4 = 0#64)
      ⟨by region, by assumption, by assumption, by assumption, by rv_fact, by rv_fact⟩ ?_
    rintro fin ⟨stores, host, code, old, edge, script⟩
    refine done _ fin high ⟨host, code, block.stack whole stores (by simpa using part) old, edge,
      script, ?_, ?_, ?_, ?_, ?_⟩
    case refine_5 => rv_keeps
    case refine_3 => rw [List.length_append, List.length_singleton]; rv_fact
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
