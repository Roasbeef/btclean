import BtcLean.Consensus.CoinbaseHeight
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.HeightCopy

/-!
  # The three forms of the height in ContextualCheckBlock of Core on RV64

  Zero and the numbers up to 16 have their own opcodes. For a larger height the function starts with
  an empty vector.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Consensus (coinbaseHeightPrefix)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u v : Nat → Word} {cell b : Word} {n cap spent : Nat} {bytes : List UInt8}
  {post : State → Prop}

/-- The script object with one byte. -/
theorem one_text {a : Word} {x : UInt8} (box : Owned p.readable p.writable 1 (a, 32))
    (size : readLE heap (a + 28#64) 4 = 1#64) (first : readLE heap a 1 = x.toBitVec.setWidth 64) :
    TempScript p H a [x] a heap := by
  have span : a.toNat + 32 ≤ 2 ^ 64 := box.read.1
  refine ⟨?_, .inl ⟨by simp, rfl⟩, ?_, spells_cons (read_one first rfl) ?_⟩
  · rw [size]
    rfl
  · rw [List.length_singleton]
    omega
  · exact fun i lt => absurd lt (Nat.not_lt_zero i)

/-- The opcode of a small height. -/
theorem small_height (one : 1 ≤ n) (few : n ≤ 16) :
    (((((BitVec.ofNat 64 n + 80#64).setWidth 32).signExtend 64 >>> 0).setWidth 8).setWidth 64 =
      (UInt8.ofNat (n + 80)).toBitVec.setWidth 64) ∧
      coinbaseHeightPrefix n = [UInt8.ofNat (n + 80)] := by
  constructor
  · interval_cases n <;> decide
  · unfold coinbaseHeightPrefix Consensus.pushInt64
    rw [ite_eq_left (by omega)]
    congr 2

/-- A script with one opcode. -/
theorem one_expected {x : UInt8} (box : Owned p.readable p.writable 1 (r 2 - 504#64, 32))
    (whole : H.Owned m (r 2 - 17488#64) 17368) (stores : Changes [(r 2 - 504#64, 32)] m heap)
    (host : Host p lib cell heap) (code : Linked p CoreBlockRV64.image heap) (old : Later p m heap)
    (size : readLE heap (r 2 - 476#64) 4 = 1#64)
    (first : readLE heap (r 2 - 504#64) 1 = x.toBitVec.setWidth 64) (u2 : u 2 = r 2 - 800#64)
    (u24 : u 24 = r 2 - 504#64) (kept : Keeps steady u v) :
    Expected p lib H cell r v m 0 [x] u heap := by
  have part : Part (r 2 - 504#64, 32) (room r) := by region
  refine ⟨host, code, one_text box ?_ first, by simp, ?_, old, u2, u24, kept⟩
  · rw [show r 2 - 504#64 + 28#64 = r 2 - 476#64 from by bv_omega]
    exact size
  · exact Since.changes (changes_parts stores (by simpa using part)) (by simpa using whole)

/-- The empty vector. -/
theorem empty_held {vec : Word} {S : Word × Nat} {R : List (Word × Nat)}
    (taken : H.Owned m S.1 S.2) (stores : Changes R m heap) (inner : ∀ q ∈ R, Part q S)
    (first : readLE heap vec 8 = 0#64) (last : readLE heap (vec + 8#64) 8 = 0#64)
    (edge : readLE heap (vec + 16#64) 8 = 0#64) (old : Frozen p m heap) :
    HeldVector p H S vec m 0 [] 0#64 0 heap := by
  refine ⟨⟨first, last, edge, le_rfl, by unfold largeLimit; omega, by decide, ?_, .inl ⟨rfl, rfl⟩,
    fun i lt => absurd lt (Nat.not_lt_zero i)⟩, fun x hit => absurd hit (Nat.not_lt_zero _), ?_,
    old⟩
  · exact ⟨⟨rfl, by decide, fun i lt => absurd lt (Nat.not_lt_zero i)⟩, by decide,
      fun i lt => absurd lt (Nat.not_lt_zero i)⟩
  · exact Since.parts (.changes stores fun q mem => taken_part taken (inner q mem)) fun q mem =>
      ⟨S, by simp, inner q mem⟩

set_option maxRecDepth 65536 in
/-- The function builds a short script, or starts with an empty vector. -/
theorem heightStart (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (small : n < 2 ^ 31)
    (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m) (u2 : u 2 = r 2 - 800#64)
    (u8 : u 8 = BitVec.ofNat 64 n) (kept : Keeps steady u v)
    (short : ∀ u heap, n ≤ 16 → Expected p lib H cell r v m 0 (coinbaseHeightPrefix n) u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 472#64, u, heap⟩ post)
    (long : ∀ u heap, 16 < n → Numeral p lib H cell n r v m [] 0#64 0 u heap →
      u 22 = BitVec.ofNat 64 n → u 23 = 0#64 →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1092#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 428#64, u, m⟩ post := by
  have whole := taken_part stackTaken (show Part (r 2 - 17488#64, 17368) _ by region)
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have old : Later p m m := .refl
  rv_run code'
  refine leads_branch (fun yes => absurd yes ?_) fun _ => ?_
  · clear * - small
    bv_omega
  refine leads_pause (known := fun fin => Changes [(r 2 - 504#64, 32)] m fin ∧
      Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p m fin ∧
      readLE fin (r 2 - 476#64) 4 = 0#64 ∧ readLE fin (r 2 - 504#64) 1 = 0#64)
    ⟨by region, by assumption, by assumption, by assumption, by rv_fact; rfl, by rv_fact; rfl⟩ ?_
  rintro fin ⟨stores, host, code, old, script, first⟩
  have code' := code .contextualCheckBlock
  rv_run code'
  refine leads_branch (fun large => ?_) fun medium => ?_
  · rv_run code' 1052
    refine leads_branch (fun zero => ?_) fun some => ?_
    · have zero : n = 0 := ofNat_zero (by omega) zero
      rv_run code' 472
      refine leads_pause (known := fun fin => Changes [(r 2 - 504#64, 32)] m fin ∧
        Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p m fin ∧
        readLE fin (r 2 - 476#64) 4 = 1#64 ∧ readLE fin (r 2 - 504#64) 1 = 0#64)
        ⟨by region, by assumption, by assumption, by assumption, by rv_fact; rfl, by rv_fact⟩ ?_
      rintro out ⟨stores, host, code, old, script, first⟩
      subst zero
      refine short _ out (by omega) (one_expected (by region) whole stores host code old script
        first ?_ ?_ ?_)
      case refine_3 => rv_keeps
      all_goals rv_fact
    · have more : 16 < n := by
        clear * - large some small
        bv_omega
      rv_run code'
      have plus : (BitVec.ofNat 64 n).toInt = n := toInt_small (by omega)
      refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
      rv_run code' 1092
      refine leads_pause (known := fun fin => Changes [(r 2 - 504#64, 32), (r 2 - 720#64, 24),
          (r 2 - 800#64, 8)] m fin ∧ Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧
          Later p m fin ∧ readLE fin (r 2 - 476#64) 4 = 0#64 ∧
          readLE fin (r 2 - 800#64) 8 = 9223372036854775807#64 ∧
          readLE fin (r 2 - 720#64) 8 = 0#64 ∧ readLE fin (r 2 - 712#64) 8 = 0#64 ∧
          readLE fin (r 2 - 704#64) 8 = 0#64)
        ⟨by region, by assumption, by assumption, by assumption, by rv_fact, by rv_fact; rfl,
          by rv_fact, by rv_fact, by rv_fact⟩ ?_
      rintro out ⟨stores, host, code, old, script, limit, first, last, edge⟩
      refine long _ out more ⟨host, code, empty_held whole stores (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by region, by region, by region⟩) first (by rw [← last]; congr 1; bv_omega)
        (by rw [← edge]; congr 1; bv_omega) old, by omega, limit, script, ?_, ?_, ?_, ?_⟩ ?_ ?_
      case refine_4 => rv_keeps
      case refine_3 => rv_fact; rfl
      all_goals rv_fact
  · have range : 1 ≤ n ∧ n ≤ 16 := by
      clear * - medium small
      bv_omega
    have ⟨op, eq⟩ := small_height range.1 range.2
    rv_run code' 472
    refine leads_pause (known := fun fin => Changes [(r 2 - 504#64, 32)] m fin ∧
      Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧ Later p m fin ∧
      readLE fin (r 2 - 476#64) 4 = 1#64 ∧
      readLE fin (r 2 - 504#64) 1 = (UInt8.ofNat (n + 80)).toBitVec.setWidth 64)
      ⟨by region, by assumption, by assumption, by assumption, by rv_fact; rfl,
        by rv_fact; exact op⟩ ?_
    rintro out ⟨stores, host, code, old, script, first⟩
    refine short _ out (by omega) (eq ▸ one_expected (by region) whole stores host code old script
      first ?_ ?_ ?_)
    case refine_3 => rv_keeps
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
