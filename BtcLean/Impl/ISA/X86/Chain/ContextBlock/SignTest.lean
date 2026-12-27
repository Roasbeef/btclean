import BtcLean.Impl.ISA.X86.Chain.ContextBlock.PushByte
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Spelled

/-!
  # The sign of the height in ContextualCheckBlock of Core on x86-64

  A number whose last byte has its high bit set gets one more byte.

  Checked claims:
  * `signTest`: the function tests the last byte of the height.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (HeldBlock HeldVector Later add_sub_cancel_word shown_slice
  taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs b : Word}
  {m heap : Memory} {r u : Nat → Word} {g : Flags} {n cap spent : Nat} {bytes low : List UInt8}
  {top : UInt8} {post : State → Prop}

/-- The sign of a byte. -/
theorem sign_top (x : UInt8) : x.toBitVec.toInt < 0 ↔ 128 ≤ x.toNat := by
  have small := x.toNat_lt
  rw [BitVec.toInt_eq_toNat_cond, UInt8.toNat_toBitVec]
  split <;> omega

/-- The number of bytes fits every register. -/
theorem count_small {k : Nat} (few : k ≤ 8) :
    ((BitVec.ofNat 64 k).setWidth 32).signExtend 64 = BitVec.ofNat 64 k ∧
      ((BitVec.ofNat 64 k).setWidth 32).setWidth 64 = BitVec.ofNat 64 k := by
  interval_cases k <;> decide

set_option maxRecDepth 65536 in
/-- The function counts the bytes. -/
theorem counted (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (few : bytes.length ≤ 8)
    (held : HeldBlock (user p) H (room r) m spent bytes b cap heap) (desk : Desk p r u heap)
    (script : readLE heap (r 4 - 412#64) 4 = 0#64)
    (size : readLE heap (r 4 - 760#64) 8 = .ofNat 64 cap) (u0 : u 0 = .ofNat 64 bytes.length)
    (u1 : u 1 = b + .ofNat 64 bytes.length) (u3 : u 3 = b) (u13 : u 13 = 0#64)
    (next : ∀ u g heap, Spelled p H r m spent bytes b cap u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2064#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2043#64, u, g, heap, fs⟩ post := by
  have ⟨code, index, manager, u4, u5, u12, df⟩ := desk
  have ⟨sign, zero⟩ := count_small few
  have code' := code .contextualCheckBlock
  have old : Later (user p) heap heap := .refl
  x_run code' 2064
  simp only [sign, zero] at code old ⊢
  refine leads_pause (known := fun fin => Desk p r u fin ∧ readLE fin (r 4 - 412#64) 4 = 0#64 ∧
    HeldBlock (user p) H (room r) m spent bytes b cap fin ∧
    readLE fin (r 4 - 760#64) 8 = .ofNat 64 cap ∧
    readLE fin (r 4 - 768#64) 8 = .ofNat 64 bytes.length)
    ⟨⟨by assumption, by x_fact, by x_fact, u4, u5, u12, df⟩, by x_fact, ?_, by x_fact, by x_fact⟩ ?_
  · exact held.stack (taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region))
      (R := [(r 4 - 768#64, 8)]) (by region) (by simpa using by region) old
  rintro fin ⟨desk, script, held, size, count⟩
  refine next _ _ fin ⟨desk.keep (l := [4, 5, 12, 48]) ?_ (by decide), held, script, size, count,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · x_keeps
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The function tests the last byte. -/
theorem signTest (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (height : n < 2 ^ 31)
    (now : Numeral p H n r m (low ++ [top]) b cap u heap)
    (u1 : u 1 = b + BitVec.ofNat 64 (low ++ [top]).length) (u13 : u 13 = 0#64)
    (done : ∀ u g heap, top.toNat < 128 →
      Spelled p H r m (low ++ [top]).length (low ++ [top]) b cap u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2064#64, u, g, heap, fs⟩ post)
    (more : ∀ u' g, 128 ≤ top.toNat → Numeral p H n r m (low ++ [top]) b cap u' heap →
      u' 1 = u 1 → u' 13 = 0#64 →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2856#64, u', g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1991#64, u, g, heap, fs⟩ post := by
  have ⟨⟨code, index, manager, u4, u5, u12, df⟩, held, few, script, u3, u14⟩ := now
  have ⟨vector, fresh, since, same⟩ := held
  have ⟨first, last, edge, fit, small, wrap, own, live, text⟩ := vector
  have code' := code .contextualCheckBlock
  have size : (low ++ [top]).length = low.length + 1 := by simp
  rw [size] at fit u1
  have own : Owned (reads p) (writes p) 1 (b, cap) := own
  have place : Shown (reads p) 1 (b + BitVec.ofNat 64 low.length, 1) :=
    shown_slice own.toShown (by omega)
  have back : b + (BitVec.ofNat 64 (low.length + 1) + 18446744073709551615#64) =
      b + BitVec.ofNat 64 low.length := by bv_omega
  have byte : readLE heap (b + BitVec.ofNat 64 low.length) 1 = top.toBitVec.setWidth 64 := by
    rw [Btcd.RiscV.readByte, text low.length (by simp)]
    simp
  have edge' := now.edge
  have old : Later (user p) heap heap := .refl
  x_run code' 2856 2013
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine more _ _ ((sign_top top).mp yes) (now.keep (l := [3, 4, 5, 12, 14, 48]) ?_ (by decide))
      ?_ ?_
    · x_keeps
    all_goals x_fact
  · have high : top.toNat < 128 := by
      have := mt (sign_top top).mpr no
      omega
    x_run code' 2064
    rw [narrow_ofNat, toInt_small32 height]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    x_run code' 2043
    simp only [add_sub_cancel_word] at code old ⊢
    refine leads_pause (known := fun fin => Desk p r u fin ∧ readLE fin (r 4 - 412#64) 4 = 0#64 ∧
      HeldBlock (user p) H (room r) m (low ++ [top]).length (low ++ [top]) b cap fin ∧
      readLE fin (r 4 - 760#64) 8 = .ofNat 64 cap)
      ⟨⟨by assumption, by x_fact, by x_fact, u4, u5, u12, df⟩, by x_fact, ?_, by x_fact⟩ ?_
    · exact (now.held.block (by omega)).stack
        (taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region))
        (R := [(r 4 - 760#64, 8)]) (by region) (by simpa using by region) old
    rintro fin ⟨desk, script, held, count⟩
    refine counted stack stackTaken (by omega) held (desk.keep (l := [4, 5, 12, 48]) ?_ (by decide))
      script count ?_ ?_ ?_ ?_ fun u g heap => done u g heap high
    · x_keeps
    · rw [size]
      x_fact
    · rw [size]
      x_fact
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
