import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.HeightStart
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Expected
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.SignTest

/-!
  # The three forms of the height in ContextualCheckBlock of Core on x86-64

  Zero and the numbers up to 16 have their own opcodes. For a larger height the function starts with
  an empty vector.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Later Since changes_parts ofNat_zero sext_word taken_part)
open BtcLean.Impl.ISA.RV64.Chain.ContextBlock (empty_held one_text small_height)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word}
  {m heap : Memory} {r u : Nat → Word} {g : Flags} {n : Nat} {post : State → Prop}

/-- A script with one opcode. -/
theorem one_expected {x : UInt8} (box : Owned (reads p) (writes p) 1 (r 4 - 440#64, 32))
    (whole : H.Owned m (r 4 - 17544#64) 17480) (stores : Changes [(r 4 - 440#64, 32)] m heap)
    (desk : Desk p r u heap) (old : Later (user p) m heap)
    (size : readLE heap (r 4 - 412#64) 4 = 1#64)
    (first : readLE heap (r 4 - 440#64) 1 = x.toBitVec.setWidth 64) (u14 : u 14 = r 4 - 440#64) :
    Expected p H r m 0 [x] u heap := by
  have part : Part (r 4 - 440#64, 32) (room r) := by region
  refine ⟨desk, one_text (p := user p) box ?_ first, by simp, ?_, old, u14⟩
  · rw [show r 4 - 440#64 + 28#64 = r 4 - 412#64 from by bv_omega]
    exact size
  · exact Since.changes (changes_parts stores (by simpa using part)) (by simpa using whole)

/-- The opcode of a small height. -/
theorem small_code (one : 1 ≤ n) (few : n ≤ 16) :
    (((((BitVec.ofNat 64 n).setWidth 32 + 80#32).setWidth 64).setWidth 8).setWidth 64 : Word) =
      (UInt8.ofNat (n + 80)).toBitVec.setWidth 64 := by
  interval_cases n <;> decide

/-- A byte has eight bits. -/
theorem clip_twice (x : BitVec 8) :
    (((x.setWidth 64 : Word) >>> 0).setWidth 8).setWidth 64 = (x.setWidth 64 : Word) := by
  simp

set_option maxRecDepth 65536 in
/-- The function builds a short script, or starts with an empty vector. -/
theorem heightStart (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (small : n < 2 ^ 31) (desk : Desk p r u m)
    (u3 : u 3 = BitVec.ofNat 64 n)
    (short : ∀ u g heap, n ≤ 16 → Expected p H r m 0 (coinbaseHeightPrefix n) u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1427#64, u, g, heap, fs⟩ post)
    (long : ∀ u g heap, 16 < n → Numeral p H n r m [] 0#64 0 u heap → u 1 = 0#64 →
      u 13 = BitVec.ofNat 64 n → u 15 = 0#64 →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1201#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 484#64, u, g, m, fs⟩ post := by
  have whole := taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region)
  have ⟨code, index, manager, u4, u5, u12, df⟩ := desk
  have code' := code .contextualCheckBlock
  have old : Later (user p) m m := .refl
  x_run code'
  rw [sext_word (by omega)]
  refine leads_branch (fun medium => ?_) fun other => ?_
  · have range : 1 ≤ n ∧ n ≤ 16 := by
      clear * - medium small
      bv_omega
    have op := small_code range.1 range.2
    have eq := (small_height range.1 range.2).2
    x_run code' 1427
    simp only [op] at code old ⊢
    refine leads_pause (known := fun fin => Changes [(r 4 - 440#64, 32)] m fin ∧ Desk p r u fin ∧
      Later (user p) m fin ∧ readLE fin (r 4 - 412#64) 4 = 1#64 ∧
      readLE fin (r 4 - 440#64) 1 = (UInt8.ofNat (n + 80)).toBitVec.setWidth 64)
      ⟨by region, ⟨by assumption, by x_fact, by x_fact, u4, u5, u12, df⟩, by assumption,
        by x_fact; rfl, by x_fact; exact clip_twice _⟩ ?_
    rintro fin ⟨stores, desk, old, script, first⟩
    refine short _ _ fin range.2 (eq ▸ one_expected (by region) whole stores
      (desk.keep (l := [4, 5, 12, 48]) ?_ (by decide)) old script first ?_)
    · x_keeps
    · x_fact
  · have other : n = 0 ∨ 16 < n := by
      clear * - other small
      bv_omega
    x_run code'
    refine leads_branch (fun yes => ?_) fun _ => ?_
    · exfalso
      clear * - yes small
      bv_omega
    x_run code'
    have low : (BitVec.ofNat 64 n).setWidth 32 = 0#32 ↔ n = 0 := by
      clear * - small
      bv_omega
    simp only [low]
    refine leads_branch (fun zero => ?_) fun some => ?_
    · subst zero
      x_run code' 1427
      refine leads_pause (known := fun fin => Changes [(r 4 - 440#64, 32)] m fin ∧
        Desk p r u fin ∧ Later (user p) m fin ∧ readLE fin (r 4 - 412#64) 4 = 1#64 ∧
        readLE fin (r 4 - 440#64) 1 = (0 : UInt8).toBitVec.setWidth 64)
        ⟨by region, ⟨by assumption, by x_fact, by x_fact, u4, u5, u12, df⟩, by assumption,
          by x_fact; rfl, by x_fact; rfl⟩ ?_
      rintro fin ⟨stores, desk, old, script, first⟩
      refine short _ _ fin (by omega) (one_expected (by region) whole stores
        (desk.keep (l := [4, 5, 12, 48]) ?_ (by decide)) old script first ?_)
      · x_keeps
      · x_fact
    · x_run code' 1201
      refine leads_pause (known := fun fin =>
        Changes [(r 4 - 440#64, 32), (r 4 - 680#64, 24)] m fin ∧
        Desk p r u fin ∧ Later (user p) m fin ∧ readLE fin (r 4 - 412#64) 4 = 0#64 ∧
        readLE fin (r 4 - 680#64) 8 = 0#64 ∧ readLE fin (r 4 - 672#64) 8 = 0#64 ∧
        readLE fin (r 4 - 664#64) 8 = 0#64)
        ⟨by region, ⟨by assumption, by x_fact, by x_fact, u4, u5, u12, df⟩, by assumption,
          by x_fact; rfl, by x_fact, by x_fact, by x_fact⟩ ?_
      rintro fin ⟨stores, desk, old, script, first, last, edge⟩
      have positive : 0 ≤ ((BitVec.ofNat 64 n).setWidth 32).toInt := by
        rw [narrow_ofNat, toInt_small32 small]
        omega
      rw [ite_eq_left positive]
      refine long _ _ fin (by omega) ⟨desk.keep (l := [4, 5, 12, 48]) ?_ (by decide),
        empty_held whole stores (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨by region, by region⟩) first (by rw [← last]; congr 1; bv_omega)
          (by rw [← edge]; congr 1; bv_omega) old, by omega, script, ?_, ?_⟩ ?_ ?_ ?_
      · x_keeps
      all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
