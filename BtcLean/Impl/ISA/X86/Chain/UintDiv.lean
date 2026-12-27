import BtcLean.Impl.ISA.X86.Chain.UintBits
import BtcLean.Impl.ISA.X86.Chain.UintDivFrame
import BtcLean.Impl.ISA.X86.Chain.UintDivLoop
import BtcLean.Impl.ISA.X86.Chain.UintShl
import BtcLean.Impl.ISA.X86.Chain.UintShr

/-!
  # The division of 256-bit numbers in Core on x86-64

  The function aligns a copy of the divisor with a copy of the dividend. Then
  it goes down one bit at a time. It subtracts the shifted divisor where it
  fits and sets the bit of the quotient.

  Checked claims:
  * `leads_uintDiv`: for a divisor that is not zero the function writes the
    quotient.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags} {s d n : Nat} {post : State → Prop}

/-- What the numbers in memory say about `n / d`. The divisor is shifted by
`s`, and the bits from `t` on are done. -/
private structure Held (r : Nat → Word) (heap : Memory) (d n s t : Nat) : Prop where
  divisor : number heap (r 4 - 168#64) 32 = d * 2 ^ s
  whole : n = number heap (r 7) 32 * d + number heap (r 4 - 136#64) 32
  rest : number heap (r 4 - 136#64) 32 < d * 2 ^ t
  clean : number heap (r 7) 32 % 2 ^ t = 0

/-- A number without bits below `s + 1` has none below `s`. -/
private theorem fewer {q : Nat} (h : q % 2 ^ (s + 1) = 0) : q % 2 ^ s = 0 :=
  Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 (Nat.le_succ s)).trans (Nat.dvd_of_mod_eq_zero h))

/-- The numbers after a subtraction. -/
private theorem taken {q k : Nat} (le : d * 2 ^ s ≤ k) (whole : n = q * d + k) :
    n = (q + 2 ^ s) * d + (k - d * 2 ^ s) := by
  rw [whole, Nat.add_mul, Nat.mul_comm (2 ^ s)]
  omega

section
variable (host : Host p lib fs) (df : Forward r)
  (shown : Shown (reads p) 16 (12692032#64, 16)) (fixed : Fixed (writes p) (12692032#64, 16))
  (stack : Owned (reads p) (writes p) 16 (r 4 - 248#64, 248))
  (num : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 248#64, 248) (r 7, 32))

include host df shown fixed stack num gap

set_option maxRecDepth 65536 in
omit df shown fixed num in
/-- The function goes down one bit. -/
private theorem next (code : Linked p CoreUintAMD64.image heap)
    (regs : UintDivRegs r (BitVec.ofNat 64 s) u) (frame : UintDivFrame fs r m heap)
    (few : s < 256) (held : Held r heap d n s s)
    (exit : ∀ u g heap, Linked p CoreUintAMD64.image heap → u 3 = r 7 → u 4 = r 4 - 168#64 →
      Forward u → UintDivFrame fs r m heap → number heap (r 7) 32 = n / d →
      Leads p lib ⟨coreAMD64UintDivBase + 125#64, u, g, heap, fs⟩ post)
    (again : ∀ k u g heap, s = k + 1 → Linked p CoreUintAMD64.image heap →
      UintDivRegs r (BitVec.ofNat 64 k) u → UintDivFrame fs r m heap → Held r heap d n k (k + 1) →
      Leads p lib ⟨coreAMD64UintDivBase + 192#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64UintDivBase + 356#64, u, g, heap, fs⟩ post := by
  obtain ⟨u3, u4, u5, u12, u13, u14, u15, forward⟩ := regs
  obtain ⟨divisor, whole, rest, clean⟩ := held
  obtain ⟨s15, s14, s13, s12, s5, s3, sg, written⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .uintDiv
  x_run code'
  x_call leads_uintShr host code with q next changes ⟨result, shifted⟩
  have moved : Changes [(r 4 - 248#64, 112)] heap next := by region
  have low : number next (r 4 - 136#64) 32 = number heap (r 4 - 136#64) 32 :=
    number_changes moved (by region)
  have quotient : number next (r 7) 32 = number heap (r 7) 32 :=
    number_changes moved (by region)
  have frame : UintDivFrame fs r m next := by constructor <;> x_fact
  rw [← sub_literal _ (b := 168) (c := 18446744073709551448) rfl,
    show (BitVec.setWidth 32 1#64).toNat = 1 from rfl, Nat.pow_one] at shifted
  have code' := code .uintDiv
  x_run code'
  rw [narrow_ofNat, toNat_small32 (by omega)]
  cases s with
  | zero =>
    rw [ite_eq_left (by decide)]
    refine exit _ _ _ code (by x_fact) (by x_fact) (by x_fact) frame ?_
    rw [quotient, whole, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
      Nat.add_zero]
  | succ k =>
    rw [ite_eq_right (by omega)]
    have code' := code .uintDiv
    x_run code' 192
    have less : (BitVec.ofNat 32 (k + 1) - 1#32).setWidth 64 = BitVec.ofNat 64 k := by
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel, wide_small (by omega)]
    rw [less]
    refine again k _ _ _ rfl code (by constructor <;> x_fact) frame ⟨?_, ?_, ?_, ?_⟩
    · rw [shifted, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
    · rw [quotient, low, whole]
    · rw [low]
      exact rest
    · rw [quotient]
      exact clean

set_option maxRecDepth 65536 in
omit df in
/-- The main loop from bit `s` on. -/
private theorem bits (one : readLE m 12692032#64 8 = 18446744073709551615#64)
    (two : readLE m 12692040#64 8 = 18446744073709551615#64)
    (code : Linked p CoreUintAMD64.image heap)
    (regs : UintDivRegs r (BitVec.ofNat 64 s) u) (frame : UintDivFrame fs r m heap)
    (few : s < 256) (held : Held r heap d n s (s + 1))
    (exit : ∀ u g heap, Linked p CoreUintAMD64.image heap → u 3 = r 7 → u 4 = r 4 - 168#64 →
      Forward u → UintDivFrame fs r m heap → number heap (r 7) 32 = n / d →
      Leads p lib ⟨coreAMD64UintDivBase + 125#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64UintDivBase + 192#64, u, g, heap, fs⟩ post := by
  induction s using Nat.strong_induction_on generalizing u g heap with
  | _ s ih =>
    have order := fun u g => @uintDiv_compare p lib fs heap r u g 7 post host stack code
      (BitVec.ofNat 64 s)
    have minus := fun u g => @uintDiv_subtract p lib fs heap r u g post host stack code
      (BitVec.ofNat 64 s) shown fixed
    have ⟨guard, guardFixed, keep, _, _⟩ := host
    obtain ⟨u3, u4, u5, u12, u13, u14, u15, forward⟩ := regs
    obtain ⟨divisor, whole, rest, clean⟩ := held
    have ⟨s15, s14, s13, s12, s5, s3, sg, written⟩ := frame
    have code' := code .uintDiv
    x_run code' 200
    refine order _ _ (by constructor <;> x_fact) (by x_fact) (by decide)
      (fun i one two => by omega) ?_ ?_
    · intro u g regs less
      rw [divisor] at less
      exact next host stack gap code regs frame few
        ⟨divisor, whole, less, fewer clean⟩ exit fun k u g heap eq code regs frame held =>
          ih k (by omega) code regs frame (by omega) held
    · intro u g regs le
      refine minus _ _ (by x_fact) (by x_fact) regs le fun u g mid code regs changes value => ?_
      have quotient : number mid (r 7) 32 = number heap (r 7) 32 :=
        number_changes changes (by region)
      have same : number mid (r 4 - 168#64) 32 = number heap (r 4 - 168#64) 32 :=
        number_changes changes (by region)
      refine uintDiv_mark host num code regs few (by rwa [quotient])
        fun u g last code regs changes' value' => ?_
      have low : number last (r 4 - 136#64) 32 = number mid (r 4 - 136#64) 32 :=
        number_changes changes' (by region)
      have same' : number last (r 4 - 168#64) 32 = number mid (r 4 - 168#64) 32 :=
        number_changes changes' (by region)
      rw [divisor] at le value
      refine next host stack gap code regs (by constructor <;> x_fact) few
        ⟨?_, ?_, ?_, ?_⟩ exit fun k u g heap eq code regs frame held =>
          ih k (by omega) code regs frame (by omega) held
      · rw [same', same, divisor]
      · rw [value', quotient, low, value]
        exact taken le whole
      · rw [low, value]
        rw [Nat.pow_succ, ← Nat.mul_assoc] at rest
        omega
      · rw [value', quotient, Nat.add_mod_right]
        exact fewer clean

end

/-- The shifted divisor fits, and the dividend is less than twice as large. -/
private theorem aligned (few : Nat.size n ≤ 256) (some : 0 < Nat.size d)
    (le : Nat.size d ≤ Nat.size n) :
    d * 2 ^ (Nat.size n - Nat.size d) % 2 ^ 256 = d * 2 ^ (Nat.size n - Nat.size d) ∧
      n < d * 2 ^ (Nat.size n - Nat.size d + 1) := by
  constructor
  · apply Nat.mod_eq_of_lt
    calc d * 2 ^ (Nat.size n - Nat.size d)
        < 2 ^ Nat.size d * 2 ^ (Nat.size n - Nat.size d) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self d) (by positivity)
      _ = 2 ^ Nat.size n := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) few
  · calc n < 2 ^ Nat.size n := Nat.lt_size_self n
      _ = 2 ^ (Nat.size d - 1) * 2 ^ (Nat.size n - Nat.size d + 1) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ d * 2 ^ (Nat.size n - Nat.size d + 1) :=
          Nat.mul_le_mul_right _ (Nat.lt_size.mp (by omega))

/-- A shorter number is smaller. -/
private theorem shorter (lt : Nat.size n < Nat.size d) : n < d :=
  Nat.lt_of_not_le fun le => Nat.not_lt.mpr (Nat.size_le_size le) lt

/-- Four equal words give equal numbers. -/
private theorem copied {a b : Word} (one : readLE heap b 8 = readLE m a 8)
    (two : readLE heap (b + 8#64) 8 = readLE m (a + 8#64) 8)
    (three : readLE heap (b + 16#64) 8 = readLE m (a + 16#64) 8)
    (four : readLE heap (b + 24#64) 8 = readLE m (a + 24#64) 8) :
    number heap b 32 = number m a 32 := by
  rw [number_quads, number_quads, one, two, three, four]

set_option maxRecDepth 65536 in
/-- The number at RDI divided by the number at RSI, which is not zero. -/
theorem leads_uintDiv (host : Host p lib fs) (code : Linked p CoreUintAMD64.image m)
    (ones : Constant p coreAMD64OnesBase coreAMD64Ones m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 248#64, 248)) (top : Shown (reads p) 8 (r 4, 8))
    (num : Owned (reads p) (writes p) 4 (r 7, 32)) (den : Shown (reads p) 4 (r 6, 32))
    (gap : Apart (r 4 - 248#64, 248) (r 7, 32)) (gap' : Apart (r 4 - 248#64, 248) (r 6, 32))
    (back : Apart (r 4, 8) (r 7, 32)) (some : number m (r 6) 32 ≠ 0) :
    Leads p lib ⟨coreAMD64UintDivBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64UintDivBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 248#64, 248)]
        fun q heap => q 0 = r 7 ∧
          number heap (r 7) 32 = number m (r 7) 32 / number m (r 6) 32) := by
  have shown : Shown (reads p) 16 (12692032#64, 16) := ones.shown
  have fixed : Fixed (writes p) (12692032#64, 16) := ones.fixed
  have one : readLE m 12692032#64 8 = 18446744073709551615#64 := ones.read 0 8 _ (by decide)
  have two : readLE m 12692040#64 8 = 18446744073709551615#64 := ones.read 8 8 _ (by decide)
  have loop := fun s u g heap post => @bits p lib fs m heap r u g s (number m (r 6) 32)
    (number m (r 7) 32) post host shown fixed stack num gap one two
  have leave := fun u g heap => @leave_uintDiv p lib fs m heap r u f g
    (fun heap => number heap (r 7) 32 = number m (r 7) 32 / number m (r 6) 32) host link stack top
    num back
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .uintDiv
  x_run code' 96
  suffices rest : ∀ u g mid, Linked p CoreUintAMD64.image mid → u 3 = r 7 → u 4 = r 4 - 168#64 →
      u 7 = r 4 - 136#64 → u 13 = r 4 - 168#64 → u 14 = r 4 - 136#64 → Forward u →
      UintDivFrame fs r m mid → number mid (r 4 - 168#64) 32 = number m (r 6) 32 →
      number mid (r 4 - 136#64) 32 = number m (r 7) 32 → number mid (r 7) 32 = 0 →
      Leads p lib ⟨coreAMD64UintDivBase + 96#64, u, g, mid, fs⟩
        (Returned saved ⟨coreAMD64UintDivBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 248#64, 248)]
          fun q heap => q 0 = r 7 ∧
            number heap (r 7) 32 = number m (r 7) 32 / number m (r 6) 32) by
    refine rest _ _ _ code (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
      (by constructor <;> x_fact) (by apply copied <;> x_fact) (by apply copied <;> x_fact) ?_
    rw [number_quads]
    simp only [readMemory]
    rfl
  clear code code'
  intro u g mid code u3 u4 u7 u13 u14 forward frame divisor dividend zeros
  obtain ⟨s15, s14, s13, s12, s5, s3, sg, written⟩ := frame
  have code' := code .uintDiv
  x_run code'
  x_call leads_uintBits host code with q heap changes size
  x_run code'
  x_call leads_uintBits host code with q' heap' changes' size'
  have moved : Changes [(r 4 - 248#64, 80)] mid heap' := by region
  have frame : UintDivFrame fs r m heap' := by constructor <;> x_fact
  have divisor : number heap' (r 4 - 168#64) 32 = number m (r 6) 32 :=
    (number_changes moved (by region)).trans divisor
  have dividend : number heap' (r 4 - 136#64) 32 = number m (r 7) 32 :=
    (number_changes moved (by region)).trans dividend
  have zeros : number heap' (r 7) 32 = 0 := (number_changes moved (by region)).trans zeros
  have large := number_lt m (r 7) 32
  have large' := number_lt m (r 6) 32
  clear one two
  generalize number m (r 6) 32 = d at *
  generalize number m (r 7) 32 = n at *
  rw [show 256 ^ 32 = 2 ^ 256 by norm_num] at large large'
  have few : Nat.size n ≤ 256 := Nat.size_le.mpr large
  have few' : Nat.size d ≤ 256 := Nat.size_le.mpr large'
  have some : 0 < Nat.size d := Nat.size_pos.mpr (Nat.pos_of_ne_zero some)
  have code' := code .uintDiv
  x_run code'
  rw [narrow_ofNat, ite_eq_right (fun h => by
    have := congrArg BitVec.toNat h
    rw [toNat_small32 (by omega)] at this
    change _ = 0 at this
    omega)]
  x_run code'
  simp only [narrow_ofNat, toInt_small32 (show Nat.size n < 2 ^ 31 by omega),
    toInt_small32 (show Nat.size d < 2 ^ 31 by omega), Nat.cast_le]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have ⟨fits, rest⟩ := aligned few some h
    x_run code'
    have gap32 : (BitVec.ofNat 32 (Nat.size n) - BitVec.ofNat 32 (Nat.size d)).setWidth 64 =
        BitVec.ofNat 64 (Nat.size n - Nat.size d) := by
      apply BitVec.eq_of_toNat_eq
      rw [wide_toNat, BitVec.toNat_sub, toNat_small32 (by omega), toNat_small32 (by omega),
        toNat_small (by omega)]
      omega
    simp only [narrow_ofNat, gap32]
    x_call leads_uintShl host code with q'' next changes'' ⟨result, shifted⟩
    rw [narrow_ofNat, toNat_small32 (by omega), fits,
      ← sub_literal _ (b := 168) (c := 18446744073709551448) rfl] at shifted
    have moved : Changes [(r 4 - 248#64, 112)] heap' next := by region
    have frame : UintDivFrame fs r m next := by
      obtain ⟨s15, s14, s13, s12, s5, s3, sg, written⟩ := frame
      constructor <;> x_fact
    have low : number next (r 4 - 136#64) 32 = n :=
      (number_changes moved (by region)).trans dividend
    have quotient : number next (r 7) 32 = 0 := (number_changes moved (by region)).trans zeros
    refine loop (Nat.size n - Nat.size d) _ _ _ _ code (by constructor <;> x_fact) frame (by omega)
      ⟨shifted, ?_, ?_, ?_⟩ fun u g heap code u3 u4 forward frame done =>
        leave _ _ _ code u3 u4 forward frame done
    · rw [quotient, low, Nat.zero_mul, Nat.zero_add]
    · rwa [low]
    · rw [quotient, Nat.zero_mod]
  · refine leave _ _ _ code (by x_fact) (by x_fact) (by x_fact) frame ?_
    rw [zeros, Nat.div_eq_of_lt (shorter (Nat.lt_of_not_le h))]

end BtcLean.Impl.ISA.X86.Chain
