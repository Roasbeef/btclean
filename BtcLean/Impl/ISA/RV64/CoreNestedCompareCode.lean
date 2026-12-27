import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.RV64.CoreNestedCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashObject
import BtcLean.Impl.ISA.RV64.CoreVectorRelease
import BtcLean.Impl.ISA.Slices

/-!
  # The comparison with the push of the redeem script on RV64

  For a nested witness program the unlocking script must be exactly the push
  of the redeem script. VerifyScript compares the sizes and then the bytes.
  Each script can be short, with its bytes in the object, or long.

  Checked claims:
  * Scripts of different sizes are a mismatch.
  * For equal sizes the loop finds out if all bytes are equal.
  * In both cases the vector with the redeem script is released next.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word}
  {x y z a d q s : Word} {n l i : Nat}
  {given bytes : List UInt8}

/-- The sizes are compared. If they are equal, the loop starts. -/
private theorem compareStart (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.nested x y z) r) (obj : r 10 = R.sp + 184#64)
    (read : DataAccess p.readable (R.sig + 28#64) 4) (head : DataAccess p.readable R.sig 8)
    (small : n ≤ 1048576) (short : l ≤ 10000)
    (sig : Core.Storage m R.sig a n) (push : Core.Storage m (R.sp + 184#64) d l) :
    CheckedArrives p ⟨verifyEntry + 1772, r, m⟩ fun t =>
      Regs (R.nested x y z) t.regs ∧ t.regs 25 = r 25 ∧ t.mem = m ∧
      if n = l then t.pc = verifyEntry + 1804 ∧ t.regs 12 = a ∧ t.regs 13 = a + word n ∧
        t.regs 15 = d
      else t.pc = verifyEntry + 1824 := by
  obtain ⟨-, -, -, -, -, -, r19, -⟩ := nestedRegs hold
  have value (i : Nat) (le : i ≤ 2097152) : (word i).toNat = i := X86.Counts.value (by omega)
  have signed (i : Nat) (le : i ≤ 2097152) := X86.Counts.signed (n := i) (by omega)
  have same (i j : Nat) (le : i ≤ 2097152) (le' : j ≤ 2097152) :
      (word i == word j) = decide (i = j) := X86.Counts.same (by omega) (by omega)
  have order (q : Word) : word n + q = q + word n := BitVec.add_comm ..
  refine enterNested 118 linked (by decide) fun code ex => ?_
  have at_ : R.sp + 184#64 + 28 = R.sp + 212#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [Core.Storage, at_] at push
  replace sig : (readLE m (R.sig + 28#64) 4 = word n ∧ n ≤ 28 ∧ R.sig = a) ∨
    (readLE m (R.sig + 28#64) 4 = word (n + 29) ∧ readLE m R.sig 8 = a) := sig
  rcases push with ⟨field', le, rfl⟩ | ⟨field', ptr⟩ <;>
    rcases sig with ⟨field, le', rfl⟩ | ⟨field, ptr'⟩
  · rv_steps 1 code ex room [obj, r19, field, field', signed n (by omega), signed l (by omega),
      value l (by omega), show ¬28 < l by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [value n (by omega), show ¬28 < n by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [bne, same n l (by omega) (by omega)]
    by_cases eq : n = l
    · simp only [eq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 code ex room [r19, shifts (n := l) (by omega)] 150
      exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl, rfl, by dsimp only; decide, rfl, rfl,
        rfl⟩
    · simp only [eq, decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl, rfl, by dsimp only; decide⟩
  · rv_steps 1 code ex room [obj, r19, field, field', signed (n + 29) (by omega),
      signed l (by omega), value l (by omega), show ¬28 < l by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [value (n + 29) (by omega), show 28 < n + 29 by omega, decide_true,
      ↓reduceIte]
    rv_steps 1 code ex room [X86.Counts.unbias, signed n (by omega), bne,
      same n l (by omega) (by omega)]
    by_cases eq : n = l
    · simp only [eq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 code ex room [r19, ptr', ← eq, order] 150
      exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl, rfl, by dsimp only; decide, rfl, rfl,
        rfl⟩
    · simp only [eq, decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl, rfl, by dsimp only; decide⟩
  · rv_steps 1 code ex room [obj, r19, field, field', signed n (by omega),
      signed (l + 29) (by omega), value (l + 29) (by omega), show 28 < l + 29 by omega,
      decide_true, ↓reduceIte]
    rv_steps 1 code ex room [X86.Counts.unbias, signed l (by omega), value n (by omega),
      show ¬28 < n by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [bne, same n l (by omega) (by omega)]
    by_cases eq : n = l
    · simp only [eq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 code ex room [obj, ptr] 140
      rv_steps 1 code ex room [r19, shifts (n := l) (by omega)] 150
      exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl, rfl, by dsimp only; decide, rfl, rfl,
        rfl⟩
    · simp only [eq, decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl, rfl, by dsimp only; decide⟩
  · rv_steps 1 code ex room [obj, r19, field, field', signed (n + 29) (by omega),
      signed (l + 29) (by omega), value (l + 29) (by omega), show 28 < l + 29 by omega,
      decide_true, ↓reduceIte]
    rv_steps 1 code ex room [X86.Counts.unbias, signed l (by omega), value (n + 29) (by omega),
      show 28 < n + 29 by omega, decide_true, ↓reduceIte]
    rv_steps 1 code ex room [bne, same (l + 29) (n + 29) (by omega) (by omega)]
    by_cases eq : n = l
    · simp only [eq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 code ex room [r19, ptr, ptr', ← eq, order] 150
      exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl, rfl, by dsimp only; decide, rfl, rfl,
        rfl⟩
    · have eq' : ¬l + 29 = n + 29 := by omega
      simp only [eq, eq', decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl, rfl, by dsimp only; decide⟩

/-- One byte is compared. -/
private theorem compareByte (linked : Linked p m) (hold : Regs (R.nested x y z) r)
    (left : r 12 = a + word i) (right : r 15 = d + word i) (stop : r 13 = a + word l)
    (small : l ≤ 10000) (bound : i ≤ l) (readA : Span p.readable a l)
    (readD : Span p.readable d l) :
    CheckedArrives p ⟨verifyEntry + 1804, r, m⟩ fun t =>
      Regs (R.nested x y z) t.regs ∧ t.regs 25 = r 25 ∧ t.regs 13 = a + word l ∧ t.mem = m ∧
      if i = l then t.pc = verifyEntry + 1942 else
        if m (a + word i) = m (d + word i) then
          t.pc = verifyEntry + 1804 ∧ t.regs 12 = a + word (i + 1) ∧
            t.regs 15 = d + word (i + 1)
        else t.pc = verifyEntry + 1824 := by
  have next (q : Word) : q + word i + 1#64 = q + word (i + 1) := by
    rw [BitVec.add_assoc, show (1#64 : Word) = word 1 from rfl, X86.Counts.add]
  have test : (a + word l == a + word i) = decide (l = i) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro eq
      have := congrArg BitVec.toNat (add_left_cancel eq)
      rwa [X86.Counts.value (by omega), X86.Counts.value (by omega)] at this
    · rintro rfl
      rfl
  refine enterNested 150 linked (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [left, stop, test]
  by_cases last : l = i
  · simp only [last, decide_true, ↓reduceIte]
    exact ⟨_, .refl, hold, rfl, stop.trans (by rw [last]), rfl, by dsimp only; decide⟩
  · have r0 : DataAccess p.readable (a + word i) 1 :=
      ⟨Nat.mod_one _, readA.field i 1 (by omega)⟩
    have r1 : DataAccess p.readable (d + word i) 1 :=
      ⟨Nat.mod_one _, readD.field i 1 (by omega)⟩
    simp only [last, Ne.symm last, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked [left, right, next]
    have same : (readLE m (a + word i) 1 == readLE m (d + word i) 1) =
        decide (m (a + word i) = m (d + word i)) := by
      rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte]
      generalize m (a + word i) = u
      generalize m (d + word i) = v
      bv_decide
    rw [same]
    by_cases eq : m (a + word i) = m (d + word i)
    · simp only [eq, decide_true, ↓reduceIte]
      exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl, stop, rfl, by dsimp only; decide, rfl,
        rfl⟩
    · simp only [eq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl, stop, rfl, by dsimp only; decide⟩

/-- All bytes are compared. -/
private theorem compareBytes (linked : Linked p m) (small : l ≤ 10000)
    (readA : Span p.readable a l) (readD : Span p.readable d l) :
    ∀ e i, i + e = l → ∀ r, Regs (R.nested x y z) r → r 12 = a + word i → r 15 = d + word i →
      r 13 = a + word l → (∀ j < i, m (a + word j) = m (d + word j)) →
      CheckedArrives p ⟨verifyEntry + 1804, r, m⟩ fun t =>
        Regs (R.nested x y z) t.regs ∧ t.regs 25 = r 25 ∧ t.mem = m ∧
        ((∀ i < l, m (a + word i) = m (d + word i)) ∧ t.pc = verifyEntry + 1942 ∨
          ¬(∀ i < l, m (a + word i) = m (d + word i)) ∧ t.pc = verifyEntry + 1824) := by
  intro e
  induction e with
  | zero =>
    intro i total r hold left right stop before
    obtain ⟨t, path, regs, t25, -, mem, pc⟩ := compareByte linked hold left right stop small
      (by omega) readA readD
    obtain rfl : i = l := by omega
    exact ⟨t, path, regs, t25, mem, .inl ⟨before, by simpa using pc⟩⟩
  | succ e ih =>
    intro i total r hold left right stop before
    obtain ⟨t, path, regs, t25, t13, mem, pc⟩ := compareByte linked hold left right stop small
      (by omega) readA readD
    rw [ite_eq_right (by omega)] at pc
    by_cases same : m (a + word i) = m (d + word i)
    · rw [ite_eq_left same] at pc
      obtain ⟨pcT, g, heap⟩ := t
      dsimp only at *
      obtain ⟨rfl, t12, t15⟩ := pc
      subst mem
      obtain ⟨w, path2, regs', w25, post⟩ := ih (i + 1) (by omega) g regs t12 t15 t13
        fun j lt => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
          · exact before j lt
          · exact same
      exact ⟨w, path.trans path2, regs', w25.trans t25, post⟩
    · rw [ite_eq_right same] at pc
      exact ⟨t, path, regs, t25, mem, .inr ⟨fun all => same (all i (by omega)), pc⟩⟩

/-- In both cases the vector goes back. The return address shows the result. -/
private theorem compareLeave (linked : Linked p m) (hold : Regs (R.nested x y z) r)
    (vec : r 25 = q) (yes : Prop) [Decidable yes]
    (at_ : s = if yes then verifyEntry + 1942 else verifyEntry + 1824) :
    CheckedArrives p ⟨s, r, m⟩ fun t => t.pc = CoreWitness.releaseEntry ∧
      t.regs 1 = (if yes then verifyEntry + 1952 else verifyEntry + 1834) ∧
      Regs (R.nested x y z) t.regs ∧ t.regs 10 = q ∧ t.mem = m := by
  subst at_
  by_cases eq : yes
  · rw [ite_eq_left eq, ite_eq_left eq]
    refine enterNested 288 linked (by decide) fun code ex => ?_
    rv_steps 1 code ex linked [vec]
    exact ⟨_, .refl, by dsimp only; decide, rfl, keepRegs hold (by nested_kept), rfl, rfl⟩
  · rw [ite_eq_right eq, ite_eq_right eq]
    refine enterNested 170 linked (by decide) fun code ex => ?_
    rv_steps 1 code ex linked [vec]
    exact ⟨_, .refl, by dsimp only; decide, rfl, keepRegs hold (by nested_kept), rfl, rfl⟩

/-- The two scripts are compared, and the vector goes back. -/
theorem comparePush (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.nested x y z) r) (vec : r 25 = q) (obj : r 10 = R.sp + 184#64)
    (sig : ScriptAt p m R.sig a given 1048576) (push : ScriptAt p m (R.sp + 184#64) d bytes) :
    CheckedArrives p ⟨verifyEntry + 1772, r, m⟩ fun t => t.pc = CoreWitness.releaseEntry ∧
      t.regs 1 = (if given = bytes then verifyEntry + 1952 else verifyEntry + 1834) ∧
      Regs (R.nested x y z) t.regs ∧ t.regs 10 = q ∧ t.mem = m := by
  obtain ⟨⟨pc, g, heap⟩, path, regs, t25, mem, rest⟩ := compareStart linked room hold obj
    (field_access sig.objectRead sig.even 28#64 4 (by decide) (by decide))
    (first_access sig.objectRead sig.even 8 (by decide) (by decide)) sig.small push.small
    sig.object push.object
  dsimp only at *
  subst mem
  by_cases same : given.length = bytes.length
  · rw [ite_eq_left same] at rest
    obtain ⟨rfl, t12, t13, t15⟩ := rest
    rw [same] at t13
    obtain ⟨⟨pc, g', heap'⟩, path2, regs, u25, mem, two⟩ := compareBytes (R := R) (x := x)
      (y := y) (z := z) linked push.small (same ▸ sig.read) push.read _ 0 (Nat.zero_add _) g regs
      (t12.trans (BitVec.add_zero _).symm) (t15.trans (BitVec.add_zero _).symm) t13
      fun j lt => absurd lt (by omega)
    dsimp only at *
    subst mem
    obtain ⟨w, path3, post⟩ := compareLeave (s := pc) linked regs (u25.trans (t25.trans vec))
      (given = bytes) (by
        rcases two with ⟨all, rfl⟩ | ⟨bad, rfl⟩
        · refine (ite_eq_left ?_).symm
          rw [← sig.bytes, ← push.bytes, same]
          exact slice_congr (by have := push.small; omega) all
        · refine (ite_eq_right ?_).symm
          rintro rfl
          refine bad fun i lt => ?_
          rw [slice_byte sig.bytes lt, slice_byte push.bytes lt])
    exact ⟨w, path.trans (path2.trans path3), post⟩
  · rw [ite_eq_right same] at rest
    obtain ⟨w, path3, post⟩ := compareLeave (s := pc) linked regs (t25.trans vec)
      (given = bytes) (rest.trans (ite_eq_right fun eq => same (congrArg _ eq)).symm)
    exact ⟨w, path.trans path3, post⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
