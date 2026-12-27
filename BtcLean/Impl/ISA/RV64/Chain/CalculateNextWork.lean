import BtcLean.Consensus.Pow.Retarget
import BtcLean.Impl.ISA.RV64.Chain.GetAncestor
import BtcLean.Impl.ISA.RV64.Chain.GetCompact
import BtcLean.Impl.ISA.RV64.Chain.PowParamsAt
import BtcLean.Impl.ISA.RV64.Chain.UintCompare
import BtcLean.Impl.ISA.RV64.Chain.UintDiv
import BtcLean.Impl.ISA.RV64.Chain.UintMulWord
import BtcLean.Impl.ISA.RV64.Chain.UintToArith

/-!
  # The difficulty retarget in Core on RV64

  `CalculateNextWorkRequired` clamps the time of the last period and scales
  the old target by it. The compiler split the function in two. The first part
  handles networks that never change the target.

  Checked claims:
  * `leads_calculateNextWorkBody`, `leads_calculateNextWork`: the function
    returns `PowParams.calculateNextWorkRequired` of the last and the first
    header of a period.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (PowParams)
open BtcLean.Consensus.Pow
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {u : Nat → Word} {heap : Memory} {params : PowParams} {last first : BlockHeader} {rest es : Branch}

/-- What the function saved and the registers that it keeps. -/
private structure Frame (cell : Word) (r : Nat → Word) (m : Memory) (span : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  u2 : u 2 = r 2 - 176#64
  u8 : u 8 = BitVec.ofNat 64 span
  u9 : u 9 = r 12
  u18 : u 18 = r 10
  u19 : u 19 = cell
  kept : Keeps [3, 4, 22, 23, 24, 25, 26, 27] u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  sg : readLE heap (r 2 - 72#64) 8 = readLE m cell 8
  changes : Changes [(r 2 - 4576#64, 4576)] m heap

/-- The signed difference of two times. -/
private theorem apart_times (x y : UInt32) :
    (x.toBitVec.setWidth 64 - y.toBitVec.setWidth 64).toInt = (x.toNat : Int) - y.toNat := by
  have := x.toNat_lt
  have := y.toNat_lt
  rw [BitVec.toInt_sub, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec,
    Int.bmod_def]
  split_ifs <;> omega

/-- The compiler divides a signed number by four. -/
private theorem quarter {n : Nat} (small : n < 2 ^ 62) :
    (((BitVec.ofNat 64 n).sshiftRight 63 &&& 3#64) + BitVec.ofNat 64 n).sshiftRight 2 =
      BitVec.ofNat 64 (n / 4) := by
  have none : (BitVec.ofNat 64 n).sshiftRight 63 = 0#64 := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, toInt_small (by omega), Int.shiftRight_eq_div_pow]
    change _ = 0
    omega
  rw [none, BitVec.zero_and, BitVec.zero_add]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_small (by omega), toInt_small (by omega),
    Int.shiftRight_eq_div_pow]
  rfl

/-- A word whose signed value is the clamped time. -/
private theorem clamped {w : Word} (small : params.targetTimespan < 2 ^ 60)
    (value : w.toInt = min (max ((last.time.toNat : Int) - first.time.toNat)
      (params.targetTimespan / 4 : Nat)) (params.targetTimespan * 4 : Nat)) :
    w = BitVec.ofNat 64 (params.clampedTimespan last.time first.time) := by
  apply BitVec.eq_of_toInt_eq
  have range := PowParams.clampedTimespan_mem params last.time first.time
  rw [value, toInt_small (by omega), PowParams.clampedTimespan]
  split_ifs <;> omega

set_option maxRecDepth 65536 in
/-- The function clamps the time. -/
private theorem clamp {post : State → Prop} (host : Host p lib cell m)
    (code : Linked p CoreHeaderRV64.image m) (uint : Linked p CoreUintRV64.image m)
    (stack : Owned p.readable p.writable 16 (r 2 - 4576#64, 4576))
    (chain : BranchAt p ((r 10, last) :: rest) m) (arg : r 11 = first.time.toBitVec.setWidth 64)
    (table : PowParamsAt p (r 12) params m)
    (more : ∀ u heap, Host p lib cell heap → Linked p CoreHeaderRV64.image heap →
      Linked p CoreUintRV64.image heap → BranchAt p ((r 10, last) :: rest) heap →
      PowParamsAt p (r 12) params heap →
      Frame cell r m (params.clampedTimespan last.time first.time) u heap →
      Leads p lib ⟨coreRV64CalculateNextWorkBodyBase + 70#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CalculateNextWorkBodyBase, r, m⟩ post := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, _⟩ := host
  have ⟨⟨shown, fixed⟩, _, _, _, _, _, timespan, positive, whole, small⟩ := table
  have ⟨shown', fixed'⟩ := chain.1.fields
  have time := chain.1.time
  have code' := code .calculateNextWorkBody
  rv_run code'
  simp only [quarter (show params.targetTimespan < 2 ^ 62 by omega),
    toInt_small (show params.targetTimespan / 4 < 2 ^ 63 by omega), apart_times]
  refine leads_branch (fun h => ?_) fun h => ?_
  all_goals
    rv_run code'
    simp only [shift_left, toInt_small (show params.targetTimespan * 2 ^ 2 < 2 ^ 63 by omega),
      toInt_small (show params.targetTimespan / 4 < 2 ^ 63 by omega), apart_times]
    refine leads_branch (fun h' => ?_) fun h' => ?_
    · refine more _ _ host code uint chain table ?_
      constructor
      case u8 =>
        rv_fact
        refine clamped small ?_
        first | rw [apart_times] | rw [toInt_small (by omega)]
        omega
      all_goals rv_fact
    · rv_run code' 70
      refine more _ _ host code uint chain table ?_
      constructor
      case u8 =>
        rv_fact
        refine clamped small ?_
        rw [toInt_small (by omega)]
        omega
      all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The function encodes the new target and returns. -/
private theorem encode {value span : Nat} (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4576#64, 4576))
    (code : Linked p CoreHeaderRV64.image heap) (uint : Linked p CoreUintRV64.image heap)
    (frame : Frame cell r m span u heap) (u20 : u 20 = r 2 - 136#64)
    (target : number heap (r 2 - 136#64) 32 = value) :
    Leads p lib ⟨coreRV64CalculateNextWorkBodyBase + 236#64, u, heap⟩
      (Returned ⟨coreRV64CalculateNextWorkBodyBase, r, m⟩ [(r 2 - 4576#64, 4576)] fun q _ =>
        q 10 = (getCompact value).toBitVec.signExtend 64) := by
  obtain ⟨u2, u8, u9, u18, u19, kept, s1, s8, s9, s18, s19, s20, s21, sg, changes⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have host : Host p lib cell heap :=
    ⟨slot, slotFixed, by rv_fact, guard, guardFixed, keep, cover, null⟩
  have code' := code .calculateNextWorkBody
  rv_run code'
  rv_call leads_getCompact host uint (neg := false) with q next changes result
  rw [← sub_literal _ (b := 136) (c := 18446744073709551480) rfl, target] at result
  have code' := code .calculateNextWorkBody
  rv_run code'
  rv_run code'
  rv_return

set_option maxRecDepth 65536 in
/-- The function divides by the intended time and applies the limit. -/
private theorem divide {base span : Nat} (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4576#64, 4576))
    (code : Linked p CoreHeaderRV64.image heap) (uint : Linked p CoreUintRV64.image heap)
    (some : params.targetTimespan ≠ 0) (frame : Frame cell r m span u heap)
    (u10 : u 10 = r 2 - 136#64) (u11 : u 11 = r 2 - 104#64) (u20 : u 20 = r 2 - 136#64)
    (u21 : u 21 = r 2 - 168#64) (limit : number heap (r 2 - 168#64) 32 = params.powLimit)
    (product : number heap (r 2 - 136#64) 32 = base * (span % 2 ^ 32) % 2 ^ 256)
    (divisor : number heap (r 2 - 104#64) 32 = params.targetTimespan) :
    Leads p lib ⟨coreRV64CalculateNextWorkBodyBase + 184#64, u, heap⟩
      (Returned ⟨coreRV64CalculateNextWorkBodyBase, r, m⟩ [(r 2 - 4576#64, 4576)] fun q _ =>
        q 10 = (getCompact (params.retarget base span)).toBitVec.signExtend 64) := by
  have encode := fun u heap v => encode (u := u) (heap := heap) (span := span) (value := v)
    host link stack
  obtain ⟨u2, u8, u9, u18, u19, kept, s1, s8, s9, s18, s19, s20, s21, sg, changes⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have host : Host p lib cell heap :=
    ⟨slot, slotFixed, by rv_fact, guard, guardFixed, keep, cover, null⟩
  have some : number heap (r 2 - 104#64) 32 ≠ 0 := by rwa [divisor]
  have code' := code .calculateNextWorkBody
  rv_run code'
  rv_call leads_uintDiv host uint with q next changes ⟨result, quotient⟩
  rw [product, divisor] at quotient
  have limit : number next (r 2 - 168#64) 32 = params.powLimit :=
    (number_changes changes (by region)).trans limit
  have code' := code .calculateNextWorkBody
  rv_run code'
  rv_call leads_uintCompare host uint with q last changes result
  rw [← sub_literal _ (b := 136) (c := 18446744073709551480) rfl,
    ← sub_literal _ (b := 168) (c := 18446744073709551448) rfl, quotient, limit] at result
  have limit : number last (r 2 - 168#64) 32 = params.powLimit :=
    (number_changes changes (by region)).trans limit
  have quotient := (number_changes changes (by region)).trans quotient
  have code' := code .calculateNextWorkBody
  rv_run code'
  simp only [← Int.lt_add_one_iff, Int.zero_add, order_le_iff]
  have frame : Frame cell r m span q last := by constructor <;> rv_fact
  have same : params.retarget base span =
      if params.powLimit < base * (span % 2 ^ 32) % 2 ^ 256 / params.targetTimespan then
        params.powLimit
      else base * (span % 2 ^ 32) % 2 ^ 256 / params.targetTimespan := rfl
  refine leads_branch (fun h => ?_) fun h => ?_
  · rw [same, ite_eq_right (by omega)]
    exact encode _ _ _ code uint frame (by rv_fact) quotient
  · rw [same, ite_eq_left (by omega)]
    rv_run code' 236
    obtain ⟨u2, u8, u9, u18, u19, kept, s1, s8, s9, s18, s19, s20, s21, sg, changes⟩ := frame
    exact encode _ _ _ code uint (by constructor <;> rv_fact) (by rv_fact)
      ((number_same (m := last) (a := r 2 - 168#64) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact)).trans limit)

set_option maxRecDepth 65536 in
/-- The part after the old target: the product, the quotient and the limit. -/
private theorem scale {base span : Nat} (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4576#64, 4576))
    (code : Linked p CoreHeaderRV64.image heap) (uint : Linked p CoreUintRV64.image heap)
    (table : PowParamsAt p (r 12) params m) (frame : Frame cell r m span u heap)
    (u20 : u 20 = r 2 - 136#64) (u21 : u 21 = r 2 - 168#64)
    (limit : number heap (r 2 - 168#64) 32 = params.powLimit)
    (value : number heap (r 2 - 136#64) 32 = base) :
    Leads p lib ⟨coreRV64CalculateNextWorkBodyBase + 154#64, u, heap⟩
      (Returned ⟨coreRV64CalculateNextWorkBodyBase, r, m⟩ [(r 2 - 4576#64, 4576)] fun q _ =>
        q 10 = (getCompact (params.retarget base span)).toBitVec.signExtend 64) := by
  have divide := fun u heap => divide (u := u) (heap := heap) (span := span) (base := base)
    (params := params) host link stack
  obtain ⟨u2, u8, u9, u18, u19, kept, s1, s8, s9, s18, s19, s20, s21, sg, changes⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have host : Host p lib cell heap :=
    ⟨slot, slotFixed, by rv_fact, guard, guardFixed, keep, cover, null⟩
  have ⟨⟨shown, fixed⟩, _, _, _, _, _, timespan, positive, whole, small⟩ := table
  have code' := code .calculateNextWorkBody
  rv_run code'
  rv_call leads_uintMulWord host uint with q heap changes ⟨result, product⟩
  have limit : number heap (r 2 - 168#64) 32 = params.powLimit :=
    (number_changes changes (by region)).trans limit
  rw [← sub_literal _ (b := 136) (c := 18446744073709551480) rfl, value, narrow_signed,
    narrow_ofNat, BitVec.toNat_ofNat] at product
  have kept : Keeps [3, 4, 22, 23, 24, 25, 26, 27] q r := by rv_fact
  have code' := code .calculateNextWorkBody
  rv_run code' 184
  exact divide _ _ code uint (by omega) (by constructor <;> rv_fact) (by rv_fact) (by rv_fact)
    (by rv_fact) (by rv_fact)
    ((number_changes (rs := [(r 2 - 104#64, 32)]) (m := heap) (by region) (by region)).trans limit)
    ((number_changes (rs := [(r 2 - 104#64, 32)]) (m := heap) (by region) (by region)).trans
      product)
    (number_word (by omega) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))

/-- The ancestor at the start of the period is the first header. -/
private theorem first_entry {w : Word} (lead : 0 < params.interval)
    (period : params.interval ≤ rest.length + 1)
    (start : (last :: rest.headers)[params.interval - 1]? = some first) :
    ∃ a older, Branch.below ((w, last) :: rest) (rest.length + 1 - params.interval) =
      (a, first) :: older := by
  have size : ((w, last) :: rest).length = rest.length + 1 := List.length_cons
  have steps : ((w, last) :: rest).length - 1 - (rest.length + 1 - params.interval) =
      params.interval - 1 := by omega
  rw [Branch.below, steps]
  have head : (((w, last) :: rest).drop (params.interval - 1)).head?.map Prod.snd =
      some first := by
    rw [List.head?_drop, ← List.getElem?_map, List.map_cons]
    exact start
  cases h : ((w, last) :: rest).drop (params.interval - 1) with
  | nil => simp [h] at head
  | cons e older =>
    rw [h] at head
    exact ⟨e.1, older, by rw [← Option.some.inj head]⟩

set_option maxRecDepth 65536 in
/-- The part that computes a new target. The first header of the period is the
one `interval - 1` blocks below the last. -/
theorem leads_calculateNextWorkBody (host : Host p lib cell m)
    (code : Linked p CoreHeaderRV64.image m) (uint : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4576#64, 4576))
    (table : PowParamsAt p (r 12) params m) (chain : BranchAt p ((r 10, last) :: rest) m)
    (arg : r 11 = first.time.toBitVec.setWidth 64) (period : params.interval ≤ rest.length + 1)
    (start : (last :: rest.headers)[params.interval - 1]? = some first) :
    Leads p lib ⟨coreRV64CalculateNextWorkBodyBase, r, m⟩
      (Returned ⟨coreRV64CalculateNextWorkBodyBase, r, m⟩ [(r 2 - 4576#64, 4576)] fun q _ =>
        q 10 = (getCompact (params.retarget
          (setCompact (if params.enforceBip94 then first.bits else last.bits))
          (params.clampedTimespan last.time first.time))).toBitVec.signExtend 64) := by
  have scale := fun u heap b => scale (u := u) (heap := heap) (base := b)
    (span := params.clampedTimespan last.time first.time) (params := params) host link stack
  refine clamp host code uint stack chain arg table
    fun u heap host code uint branch now frame => ?_
  obtain ⟨u2, u8, u9, u18, u19, kept, s1, s8, s9, s18, s19, s20, s21, sg, changes⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have limit := now.limit
  have ⟨⟨shown, fixed⟩, _, _, bip94, _, spacing, timespan, positive, whole, small⟩ := table
  have ⟨shown', fixed'⟩ := chain.1.links
  have ⟨shown'', fixed''⟩ := chain.1.fields
  have height := chain.1.height
  have bits := chain.1.bits
  have code' := code .calculateNextWorkBody
  rv_run code'
  rv_call leads_uintToArith host uint with q next changes ⟨result, value⟩
  rw [limit, ← sub_literal _ (b := 168) (c := 18446744073709551448) rfl] at value
  have code' := code .calculateNextWorkBody
  rv_run code'
  simp only [flag_zero]
  refine leads_branch (fun h => ?_) fun h => ?_
  · rv_run code'
    rv_call leads_setCompact_plain host uint (bits := last.bits) with q' heap' changes'
      ⟨result', target⟩
    have limit : number heap' (r 2 - 168#64) 32 = params.powLimit :=
      (number_changes changes' (by region)).trans ((number_changes (rs := [(r 2 - 136#64, 32)])
        (m := next) (by region) (by region)).trans value)
    have code' := code .calculateNextWorkBody
    rv_run code' 154
    refine scale _ _ _ code uint table (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) limit
      ?_
    rw [← sub_literal _ (b := 136) (c := 18446744073709551480) rfl] at target
    rw [target, h]
    rfl
  · have some : params.interval - 1 < rest.length + 1 := by omega
    have lead : 0 < params.interval := Nat.div_pos whole positive
    rv_run code' 128
    rw [quotient_small64 (by omega) (by omega) positive,
      show params.targetTimespan / params.targetSpacing = params.interval from rfl,
      back_steps lead period chain.1.small]
    have code' := code .calculateNextWorkBody
    rv_run code'
    have lower : rest.length + 1 - params.interval < ((r 10, last) :: rest).length := by
      rw [List.length_cons]
      omega
    rv_call leads_getAncestor host code (es := (r 10, last) :: rest)
      (tip := Eq.trans (by rv_fact) (show r 10 = Branch.tip ((r 10, last) :: rest) from rfl))
      with q' heap' changes' found
    obtain ⟨a, older, below⟩ := first_entry (w := r 10) lead period start
    rw [below, show Branch.tip ((a, first) :: older) = a from rfl] at found
    have entry := chain.below (rest.length + 1 - params.interval)
    rw [below] at entry
    have ⟨shown, fixed⟩ := entry.1.fields
    have bits := entry.1.bits
    have limit : number heap' (r 2 - 168#64) 32 = params.powLimit :=
      (number_changes changes' (by region)).trans ((number_changes (rs := [(r 2 - 136#64, 32)])
        (m := next) (by region) (by region)).trans value)
    have code' := code .calculateNextWorkBody
    rv_run code'
    rv_call leads_setCompact_plain host uint (bits := first.bits) with q'' heap'' changes''
      ⟨result', target⟩
    have limit : number heap'' (r 2 - 168#64) 32 = params.powLimit :=
      (number_changes changes'' (by region)).trans limit
    refine scale _ _ _ code uint table (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) limit
      ?_
    rw [← sub_literal _ (b := 136) (c := 18446744073709551480) rfl] at target
    rw [target, Bool.eq_true_of_ne_false h]
    rfl

set_option maxRecDepth 65536 in
/-- `CalculateNextWorkRequired` returns the target after a period. The first
header of the period is the one `interval - 1` blocks below the last. -/
theorem leads_calculateNextWork (host : Host p lib cell m)
    (code : Linked p CoreHeaderRV64.image m) (uint : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4576#64, 4576))
    (table : PowParamsAt p (r 12) params m) (chain : BranchAt p ((r 10, last) :: rest) m)
    (arg : r 11 = first.time.toBitVec.setWidth 64) (period : params.interval ≤ rest.length + 1)
    (start : (last :: rest.headers)[params.interval - 1]? = some first) :
    Leads p lib ⟨coreRV64CalculateNextWorkBase, r, m⟩
      (Returned ⟨coreRV64CalculateNextWorkBase, r, m⟩ [(r 2 - 4576#64, 4576)] fun q _ =>
        q 10 = (params.calculateNextWorkRequired last first).toBitVec.signExtend 64) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have ⟨shown, fixed⟩ := table.fields
  have still := table.still
  have ⟨shown'', fixed''⟩ := chain.1.fields
  have bits := chain.1.bits
  have code' := code .calculateNextWork
  rv_run code'
  simp only [flag_zero]
  refine leads_branch (fun h => ?_) fun h => ?_
  · rv_run code'
    rv_run code'
    rv_call leads_calculateNextWorkBody host code uint (last := last) (first := first)
      (rest := rest) with q heap changes result
    refine leads_tail rfl (by rv_fact) (by rv_keeps) (by region) ?_
    rw [result, PowParams.calculateNextWorkRequired, h]
    rfl
  · rv_run code'
    rv_run code'
    rv_return
    rw [PowParams.calculateNextWorkRequired, Bool.eq_true_of_ne_false h]
    rfl

end BtcLean.Impl.ISA.RV64.Chain
