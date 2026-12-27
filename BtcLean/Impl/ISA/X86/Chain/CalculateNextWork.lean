import BtcLean.Impl.ISA.RV64.Chain.Period
import BtcLean.Impl.ISA.RV64.Chain.PowParamsAt
import BtcLean.Impl.ISA.X86.Chain.GetAncestor
import BtcLean.Impl.ISA.X86.Chain.GetCompact
import BtcLean.Impl.ISA.X86.Chain.UintCompare
import BtcLean.Impl.ISA.X86.Chain.UintDiv
import BtcLean.Impl.ISA.X86.Chain.UintMulWord
import BtcLean.Impl.ISA.X86.Chain.UintToArith

/-!
  # The difficulty retarget in Core on x86-64

  `CalculateNextWorkRequired` clamps the time of the last period and scales
  the old target by it. The compiler split the function in two. The first part
  handles networks that never change the target.

  Checked claims:
  * `leads_calculateNextWorkBody`, `leads_calculateNextWork`: the function
    returns `PowParams.calculateNextWorkRequired` of the last and the first
    header of a period.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch BranchAt PowParamsAt flag apart_times clamped first_entry)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (PowParams)
open BtcLean.Consensus.Pow
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {u : Nat → Word} {g : Flags} {heap : Memory} {params : PowParams} {last first : BlockHeader}
  {rest : Branch}

/-- What the function saved and the registers that it keeps. -/
private structure Frame (fs : Word) (r : Nat → Word) (m : Memory) (span : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  u3 : u 3 = BitVec.ofNat 64 span
  u4 : u 4 = r 4 - 152#64
  u5 : u 5 = r 2
  u12 : u 12 = r 7
  u13 : u 13 = r 4 - 120#64
  u14 : u 14 = r 4 - 152#64
  kept : Keeps [15] u r
  forward : Forward u
  s14 : readLE heap (r 4 - 8#64) 8 = r 14
  s13 : readLE heap (r 4 - 16#64) 8 = r 13
  s12 : readLE heap (r 4 - 24#64) 8 = r 12
  s5 : readLE heap (r 4 - 32#64) 8 = r 5
  s3 : readLE heap (r 4 - 40#64) 8 = r 3
  sg : readLE heap (r 4 - 48#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 4 - 408#64, 408)] m heap

/-- The compiler divides a signed number by four. -/
private theorem quarter {n : Nat} (small : n < 2 ^ 62) :
    (if 0 ≤ (BitVec.ofNat 64 n).toInt then BitVec.ofNat 64 n
      else BitVec.ofNat 64 n + 3#64).sshiftRight 2 = BitVec.ofNat 64 (n / 4) := by
  rw [toInt_small (by omega), ite_eq_left (by omega)]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_small (by omega), toInt_small (by omega),
    Int.shiftRight_eq_div_pow]
  rfl

/-- The two conditional moves clamp the time. -/
private theorem clamp (small : params.targetTimespan < 2 ^ 60) :
    (if (if (last.time.toBitVec.setWidth 64 - first.time.toBitVec.setWidth 64).toInt <
          (BitVec.ofNat 64 (params.targetTimespan / 4)).toInt then
          BitVec.ofNat 64 (params.targetTimespan / 4)
        else last.time.toBitVec.setWidth 64 - first.time.toBitVec.setWidth 64).toInt ≤
        (BitVec.ofNat 64 (params.targetTimespan * 2 ^ 2)).toInt then
      if (last.time.toBitVec.setWidth 64 - first.time.toBitVec.setWidth 64).toInt <
          (BitVec.ofNat 64 (params.targetTimespan / 4)).toInt then
        BitVec.ofNat 64 (params.targetTimespan / 4)
      else last.time.toBitVec.setWidth 64 - first.time.toBitVec.setWidth 64
    else BitVec.ofNat 64 (params.targetTimespan * 2 ^ 2)) =
      BitVec.ofNat 64 (params.clampedTimespan last.time first.time) := by
  refine clamped small ?_
  have low := toInt_small (show params.targetTimespan / 4 < 2 ^ 63 by omega)
  have high := toInt_small (show params.targetTimespan * 2 ^ 2 < 2 ^ 63 by omega)
  have apart := apart_times last.time first.time
  split_ifs <;> simp only [low, high, apart] at * <;> omega

set_option maxRecDepth 65536 in
/-- The function encodes the new target and returns. -/
private theorem encode {value span : Nat} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 408#64, 408)) (top : Shown (reads p) 8 (r 4, 8))
    (code : Linked p CoreHeaderAMD64.image heap) (uint : Linked p CoreUintAMD64.image heap)
    (frame : Frame fs r m span u heap) (target : number heap (r 4 - 120#64) 32 = value) :
    Leads p lib ⟨coreAMD64CalculateNextWorkBodyBase + 280#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64CalculateNextWorkBodyBase, r, f, m, fs⟩ [(r 4 - 408#64, 408)]
        fun q _ => q 0 = (getCompact value).toBitVec.setWidth 64) := by
  obtain ⟨u3, u4, u5, u12, u13, u14, kept, df, s14, s13, s12, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .calculateNextWorkBody
  x_run code'
  x_call leads_getCompact host uint (neg := false) with q next changes result
  have code' := code .calculateNextWorkBody
  x_run code'
  x_run code'
  x_return

set_option maxRecDepth 65536 in
/-- The function divides by the intended time and applies the limit. -/
private theorem divide {base span : Nat} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 408#64, 408)) (top : Shown (reads p) 8 (r 4, 8))
    (code : Linked p CoreHeaderAMD64.image heap) (uint : Linked p CoreUintAMD64.image heap)
    (ones : Constant p coreAMD64OnesBase coreAMD64Ones heap)
    (some : params.targetTimespan ≠ 0) (frame : Frame fs r m span u heap)
    (u6 : u 6 = r 4 - 88#64) (u7 : u 7 = r 4 - 120#64)
    (limit : number heap (r 4 - 152#64) 32 = params.powLimit)
    (product : number heap (r 4 - 120#64) 32 = base * (span % 2 ^ 32) % 2 ^ 256)
    (divisor : number heap (r 4 - 88#64) 32 = params.targetTimespan) :
    Leads p lib ⟨coreAMD64CalculateNextWorkBodyBase + 234#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64CalculateNextWorkBodyBase, r, f, m, fs⟩ [(r 4 - 408#64, 408)]
        fun q _ => q 0 = (getCompact (params.retarget base span)).toBitVec.setWidth 64) := by
  have encode := fun u g heap v => encode (u := u) (g := g) (heap := heap) (span := span)
    (value := v) (f := f) host link stack top
  obtain ⟨u3, u4, u5, u12, u13, u14, kept, df, s14, s13, s12, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .calculateNextWorkBody
  x_run code'
  x_call leads_uintDiv host uint with q next changes ⟨result, quotient⟩
  rw [← sub_literal _ (b := 120) (c := 18446744073709551496) rfl] at quotient
  have code' := code .calculateNextWorkBody
  x_run code'
  x_call leads_uintCompare host uint with q last changes result
  have code' := code .calculateNextWorkBody
  x_run code'
  simp only [result, sign_le_iff]
  have limit : number last (r 4 - 152#64) 32 = params.powLimit := by
    simp only [subLiteral, readNumber]
  have quotient : number last (r 4 - 120#64) 32 = _ :=
    (number_changes changes (by region)).trans
      ((number_changes (rs := [(r 4 - 160#64, 8)]) (m := next) (by region) (by region)).trans
        quotient)
  have frame : Frame fs r m span q last := by constructor <;> x_fact
  have same : params.retarget base span =
      if params.powLimit < base * (span % 2 ^ 32) % 2 ^ 256 / params.targetTimespan then
        params.powLimit
      else base * (span % 2 ^ 32) % 2 ^ 256 / params.targetTimespan := rfl
  refine leads_branch (fun h => ?_) fun h => ?_
  · rw [same, ite_eq_right (by omega)]
    exact encode _ _ _ _ code uint frame quotient
  · rw [same, ite_eq_left (by omega)]
    obtain ⟨u3, u4, u5, u12, u13, u14, kept, df, s14, s13, s12, s5, s3, sg, changes⟩ := frame
    x_run code' 280
    exact encode _ _ _ _ code uint (by constructor <;> x_fact)
      ((number_same (m := last) (a := r 4 - 152#64) (by x_fact) (by x_fact) (by x_fact)
        (by x_fact)).trans limit)

set_option maxRecDepth 65536 in
/-- The part after the old target: the product, the quotient and the limit. -/
private theorem scale {base span : Nat} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 408#64, 408)) (top : Shown (reads p) 8 (r 4, 8))
    (code : Linked p CoreHeaderAMD64.image heap) (uint : Linked p CoreUintAMD64.image heap)
    (ones : Constant p coreAMD64OnesBase coreAMD64Ones heap)
    (table : PowParamsAt (user p) (r 2) params m) (frame : Frame fs r m span u heap)
    (limit : number heap (r 4 - 152#64) 32 = params.powLimit)
    (value : number heap (r 4 - 120#64) 32 = base) :
    Leads p lib ⟨coreAMD64CalculateNextWorkBodyBase + 186#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64CalculateNextWorkBodyBase, r, f, m, fs⟩ [(r 4 - 408#64, 408)]
        fun q _ => q 0 = (getCompact (params.retarget base span)).toBitVec.setWidth 64) := by
  have divide := fun u g heap => divide (u := u) (g := g) (heap := heap) (span := span)
    (base := base) (params := params) (f := f) host link stack top
  obtain ⟨u3, u4, u5, u12, u13, u14, kept, df, s14, s13, s12, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨fields, _, _, _, _, _, timespan, positive, whole, small⟩ := table
  obtain ⟨shown, fixed⟩ := fields.user
  have code' := code .calculateNextWorkBody
  x_run code'
  x_call leads_uintMulWord host uint with q next changes ⟨result, product⟩
  have code' := code .calculateNextWorkBody
  x_run code' 234
  rw [← sub_literal _ (b := 120) (c := 18446744073709551496) rfl, narrow_wide, narrow_ofNat,
    BitVec.toNat_ofNat] at product
  have limit : number next (r 4 - 152#64) 32 = params.powLimit :=
    (number_changes changes (by region)).trans
      ((number_changes (rs := [(r 4 - 160#64, 8)]) (m := heap) (by region) (by region)).trans
        limit)
  refine divide _ _ _ code uint ones (by omega) (by constructor <;> x_fact) (by x_fact)
    (by x_fact) ?_ ?_ (number_word (by omega) (by x_fact) (by x_fact) (by x_fact) (by x_fact))
  · exact (number_changes (rs := [(r 4 - 88#64, 32)]) (m := next) (by region) (by region)).trans
      limit
  · exact (number_changes (rs := [(r 4 - 88#64, 32)]) (m := next) (by region) (by region)).trans
      product

set_option maxRecDepth 65536 in
/-- The part that computes a new target. The first header of the period is the
one `interval - 1` blocks below the last. -/
theorem leads_calculateNextWorkBody (host : Host p lib fs)
    (code : Linked p CoreHeaderAMD64.image m) (uint : Linked p CoreUintAMD64.image m)
    (ones : Constant p coreAMD64OnesBase coreAMD64Ones m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 408#64, 408)) (top : Shown (reads p) 8 (r 4, 8))
    (table : PowParamsAt (user p) (r 2) params m)
    (chain : BranchAt (user p) ((r 7, last) :: rest) m)
    (arg : r 6 = first.time.toBitVec.setWidth 64) (period : params.interval ≤ rest.length + 1)
    (start : (last :: rest.headers)[params.interval - 1]? = some first) :
    Leads p lib ⟨coreAMD64CalculateNextWorkBodyBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64CalculateNextWorkBodyBase, r, f, m, fs⟩ [(r 4 - 408#64, 408)]
        fun q _ => q 0 = (getCompact (params.retarget
          (setCompact (if params.enforceBip94 then first.bits else last.bits))
          (params.clampedTimespan last.time first.time))).toBitVec.setWidth 64) := by
  have scale := fun u g heap b code uint ones => scale (u := u) (g := g) (heap := heap) (base := b)
    (f := f) (span := params.clampedTimespan last.time first.time) (params := params) host link
    stack top code uint ones table
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have table' := table
  have ⟨fields, limit, _, bip94, _, spacing, timespan, positive, whole, small⟩ := table'
  obtain ⟨shown, fixed⟩ := fields.user
  obtain ⟨shown', fixed'⟩ := chain.1.fields.user
  obtain ⟨shown'', fixed''⟩ := chain.1.links.user
  have lead : 0 < params.interval := Nat.div_pos whole positive
  obtain ⟨a, older, below⟩ := first_entry (w := r 7) lead period start
  have entry := chain.below (rest.length + 1 - params.interval)
  rw [below] at entry
  obtain ⟨shown₁, fixed₁⟩ := entry.1.fields.user
  have bits₁ := entry.1.bits
  have time := chain.1.time
  have height := chain.1.height
  have bits := chain.1.bits
  have code' := code .calculateNextWorkBody
  x_run code'
  simp only [quarter (show params.targetTimespan < 2 ^ 62 by omega), shift_left, clamp small]
  x_call leads_uintToArith host uint with q next changes ⟨result, value⟩
  have code' := code .calculateNextWorkBody
  x_run code'
  simp only [flag_test]
  refine leads_branch (fun h => ?_) fun h => ?_
  · x_run code'
    x_call leads_setCompact_plain host uint (bits := last.bits) with q' heap' changes'
      ⟨result', target⟩
    have code' := code .calculateNextWorkBody
    x_run code' 186
    refine scale _ _ _ _ code uint ones (by constructor <;> x_fact) ?_ ?_
    · simp only [subLiteral, readNumber]
    · simp only [subLiteral, readNumber]
      rw [h]
      rfl
  · have ⟨divisor, _⟩ := division_some (b := params.targetSpacing) (by omega) positive
    have lower : rest.length + 1 - params.interval < ((r 7, last) :: rest).length := by
      rw [List.length_cons]
      omega
    x_run code'
    rw [sdiv_small (by omega) (by omega),
      show params.targetTimespan / params.targetSpacing = params.interval from rfl,
      back_small period]
    x_call leads_getAncestor host code (es := (r 7, last) :: rest)
      (h := rest.length + 1 - params.interval)
      (tip := Eq.trans (by x_fact) (show r 7 = Branch.tip ((r 7, last) :: rest) from rfl))
      with q' heap' changes' found
    rw [below, show Branch.tip ((a, first) :: older) = a from rfl] at found
    have code' := code .calculateNextWorkBody
    x_run code'
    x_call leads_setCompact_plain host uint (bits := first.bits) with q'' heap'' changes''
      ⟨result', target⟩
    refine scale _ _ _ _ code uint ones (by constructor <;> x_fact) ?_ ?_
    · simp only [subLiteral, readNumber]
    · simp only [subLiteral, readNumber]
      rw [Bool.eq_true_of_not_eq_false h]
      rfl

set_option maxRecDepth 65536 in
/-- `CalculateNextWorkRequired` returns the target after a period. The first
header of the period is the one `interval - 1` blocks below the last. -/
theorem leads_calculateNextWork (host : Host p lib fs)
    (code : Linked p CoreHeaderAMD64.image m) (uint : Linked p CoreUintAMD64.image m)
    (ones : Constant p coreAMD64OnesBase coreAMD64Ones m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 408#64, 408)) (top : Shown (reads p) 8 (r 4, 8))
    (table : PowParamsAt (user p) (r 2) params m)
    (chain : BranchAt (user p) ((r 7, last) :: rest) m)
    (arg : r 6 = first.time.toBitVec.setWidth 64) (period : params.interval ≤ rest.length + 1)
    (start : (last :: rest.headers)[params.interval - 1]? = some first) :
    Leads p lib ⟨coreAMD64CalculateNextWorkBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64CalculateNextWorkBase, r, f, m, fs⟩ [(r 4 - 408#64, 408)]
        fun q _ => q 0 = (params.calculateNextWorkRequired last first).toBitVec.setWidth 64) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨shown, fixed⟩ := table.fields.user
  have still := table.still
  obtain ⟨shown', fixed'⟩ := chain.1.fields.user
  have bits := chain.1.bits
  have code' := code .calculateNextWork
  x_run code'
  simp only [flag_test]
  refine leads_branch (fun h => ?_) fun h => ?_
  · x_run code'
    x_run code'
    x_tail leads_calculateNextWorkBody host code uint ones (last := last) (first := first)
      (rest := rest) with q last result
    rw [result, PowParams.calculateNextWorkRequired, h]
    rfl
  · x_run code'
    x_run code'
    x_return
    rw [PowParams.calculateNextWorkRequired, Bool.eq_true_of_not_eq_false h]
    rfl

end BtcLean.Impl.ISA.X86.Chain
