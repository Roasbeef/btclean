import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Headed
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.SignByte
import BtcLean.Impl.ISA.RV64.Chain.CopyLoop

/-!
  # The push of the height in ContextualCheckBlock of Core on RV64

  The function appends the length and the bytes of the height to the empty script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u v : Nat → Word} {cell b : Word} {n cap spent : Nat} {bytes : List UInt8}
  {post : State → Prop}

/-- The code extends and cuts the number of bytes, which does not change it. -/
theorem few_words {k : Nat} (few : k ≤ 5) :
    ((BitVec.ofNat 64 k).setWidth 32).signExtend 64 = BitVec.ofNat 64 k ∧
      (((BitVec.ofNat 64 k &&& 255#64) >>> 0).setWidth 8).setWidth 64 = BitVec.ofNat 64 k ∧
      ((1#64 + BitVec.ofNat 64 k).setWidth 32).signExtend 64 = BitVec.ofNat 64 (k + 1) := by
  interval_cases k <;> decide

set_option maxRecDepth 65536 in
/-- The function appends the length. -/
theorem pushLength (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (moves : lib.Covers (moveLibrary p))
    (now : Spelled p lib H cell r v m spent bytes b cap u heap) (some : 0 < bytes.length)
    (few : bytes.length ≤ 5)
    (next : ∀ u heap, Headed p lib H cell r v m spent bytes b cap u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1500#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1410#64, u, heap⟩ post := by
  obtain ⟨host, code, held, edge, script, u2, u22, u25, u26, kept⟩ := now
  have whole := taken_part stackTaken (show Part (r 2 - 17488#64, 17368) _ by region)
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have old : Later p heap heap := .refl
  have gap := held.fresh.apart stackTaken
  have still := host.keep
  have few' : (BitVec.ofNat 64 bytes.length).toNat = bytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have none : (0 : Nat) < 2 ^ 64 := by omega
  rv_run code'
  rw [add_sub_cancel_word]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  have flat : (0#64 : Word) >>> 32 = 0#64 := rfl
  rv_run code' 1444
  rv_run code' 1444
  rw [flat]
  rv_run code' 1468
  rv_run code' 1468
  rw [flat]
  rv_run code'
  rv_call (leads_move (n := 0) (al := 1) (be := 1) moves) with q mid changes _
  have script : readLE mid (r 2 - 476#64) 4 = 0#64 := by rv_fact
  have edge : readLE mid (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap := by rv_fact
  have ⟨wide, low, _⟩ := few_words few
  rv_run code' 1500
  rw [wide]
  refine leads_pause (known := fun fin => Changes [(r 2 - 504#64, 32), (r 2 - 4896#64, 4096)] heap
      fin ∧ Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p heap fin ∧
      readLE fin (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap ∧ readLE fin (r 2 - 476#64) 4 = 1#64 ∧
      readLE fin (r 2 - 504#64) 1 = BitVec.ofNat 64 bytes.length)
    ⟨by region, by assumption, by assumption, by assumption, by rv_fact, by rv_fact; rfl,
      by rv_fact; exact low⟩ ?_
  rintro fin ⟨stores, host, code, old, edge, script, first⟩
  refine next _ fin ⟨host, code, held.stack whole stores (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region⟩) old, edge, script, first, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_9 => rv_keeps
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
