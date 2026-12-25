import BtcLean.Impl.ISA.X86.CheckSigEnter
import BtcLean.Impl.ISA.X86.CheckSigHelperMemory

/-!
  # The body of x86-64 EvalChecksig in tapscript

  After the prologue the helper charges 50 units of the budget for a
  signature with bytes, tests the size of the key and either returns or
  jumps to the Schnorr check of the checker. Every return goes through the
  epilogue at +605.

  Checked claims:
  * `charge`: the budget drops by 50, and a negative result leads to +800.
  * `keyAfter`, `keyBefore`: the size of the key selects the next site.
  * `upgrade`: without the policy flag every unknown key type succeeds.
  * `fail`, `one`, `leave`: the returns restore the caller's registers.
  * `tail`: the tail call passes the six arguments of the Schnorr check.
-/

namespace BtcLean.Impl.ISA.X86.TapCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (Linked Room here entered stackRange Code bodySaved)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {q : Nat → Word} {f : Flags}
  {sp fs checker err kb ke exec w0 : Word}

/-- A set byte is not zero in the high byte of a word. -/
private theorem set_byte {m : Memory} {a : Word} (set : readLE m a 1 ≠ 0) :
    (readLE m a 1 <<< 56 == BitVec.zeroExtend 64 0#8 <<< 56) = false := by
  have byte : readLE m a 1 = (m a).zeroExtend 64 := by simp [readLE]
  rw [byte] at set ⊢
  generalize m a = b at set ⊢
  simp only [beq_eq_false_iff_ne, ne_eq]
  bv_decide

/-- A signature with bytes spends 50 units of the budget. -/
theorem charge (code : Linked p m) (execAt : q 8 = exec)
    (ir : UserSpan p.readable (exec + 74#64) 1) (init : readLE m (exec + 74#64) 1 ≠ 0)
    (br : UserSpan p.readable (exec + 80#64) 8) (bw : UserSpan p.writable (exec + 80#64) 8)
    (budget : readLE m (exec + 80#64) 8 = w0) :
    CheckedArrives p ⟨here + 153, q, f, m, fs⟩ (fun t =>
      t.pc = (if (w0 - 50#64).toInt < 0 then here + 800 else here + 175) ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (exec + 80#64) (w0 - 50#64) ∧ t.regs = q) := by
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  x86_walk code ex code [execAt, budget, set_byte init, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨br, bw⟩, (store_next code ex bw fun code => ?_).2⟩
  x86_steps 1 code ex code []
  have minus : w0 - 50#64 = w0 + 18446744073709551566#64 := by bv_omega
  by_cases neg : (w0 - 50#64).toInt < 0
  · have neg' : (w0 + 18446744073709551566#64).toInt < 0 := minus ▸ neg
    simp only [neg, neg', decide_true, ↓reduceIte, BitVec.reduceOfInt, BitVec.reduceAdd]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  · have neg' : ¬(w0 + 18446744073709551566#64).toInt < 0 := minus ▸ neg
    simp only [neg, neg', decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The size of the key after a signature with bytes. -/
theorem keyAfter (code : Linked p m) (top : q 4 = sp)
    (kr0 : UserSpan p.readable (q 12) 8) (kr8 : UserSpan p.readable (q 12 + 8#64) 8)
    (first : readLE m (q 12) 8 = kb) (last : readLE m (q 12 + 8#64) 8 = ke) :
    CheckedArrives p ⟨here + 175, q, f, m, fs⟩ (fun t =>
      t.pc = (if ke = kb then here + 864 else if ke - kb = 32#64 then here + 202 else here + 319) ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs 4 = sp ∧ t.regs 1 = kb ∧
      ∀ j, j ≠ 0 → j ≠ 1 → t.regs j = q j) := by
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  x86_walk code ex code [top, first, last]
  by_cases same : ke = kb
  · simp only [same, beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, top, by simp [put_apply],
      fun j a b => by simp [put_apply, a, b]⟩
  · have ne : (ke == kb) = false := beq_eq_false_iff_ne.mpr same
    simp only [same, ne, Bool.false_eq_true, ↓reduceIte]
    x86_walk code ex code [top]
    by_cases size : ke - kb = 32#64
    · have size' : ke + -kb = 32#64 := by rwa [← BitVec.sub_eq_add_neg]
      simp (config := { decide := true }) only [size', ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, top, by simp [put_apply],
        fun j a b => by simp [put_apply, a, b]⟩
    · have size' : (ke + -kb == 32#64) = false := by
        rw [← BitVec.sub_eq_add_neg]; exact beq_eq_false_iff_ne.mpr size
      have size'' : ¬ke + -kb = 32#64 := by rwa [← BitVec.sub_eq_add_neg]
      simp only [size'', size', Bool.not_false, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, top, by simp [put_apply],
        fun j a b => by simp [put_apply, a, b]⟩

/-- The size of the key after an empty signature. -/
theorem keyBefore (code : Linked p m) (top : q 4 = sp)
    (kr0 : UserSpan p.readable (q 12) 8) (kr8 : UserSpan p.readable (q 12 + 8#64) 8)
    (first : readLE m (q 12) 8 = kb) (last : readLE m (q 12 + 8#64) 8 = ke) :
    CheckedArrives p ⟨here + 288, q, f, m, fs⟩ (fun t =>
      t.pc = (if ke = kb then here + 864 else if ke - kb = 32#64 then here + 928 else here + 319) ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs 4 = sp ∧ ∀ j, j ≠ 0 → j ≠ 2 → t.regs j = q j) := by
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  x86_walk code ex code [top, first, last]
  by_cases same : ke = kb
  · simp only [same, beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, top,
      fun j a b => by simp [put_apply, a, b]⟩
  · have ne : (ke == kb) = false := beq_eq_false_iff_ne.mpr same
    simp only [same, ne, Bool.false_eq_true, ↓reduceIte]
    x86_walk code ex code [top]
    by_cases size : ke - kb = 32#64
    · have size' : ke + -kb = 32#64 := by rwa [← BitVec.sub_eq_add_neg]
      simp (config := { decide := true }) only [size', ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, top,
        fun j a b => by simp [put_apply, a, b]⟩
    · have size' : (ke + -kb == 32#64) = false := by
        rw [← BitVec.sub_eq_add_neg]; exact beq_eq_false_iff_ne.mpr size
      have size'' : ¬ke + -kb = 32#64 := by rwa [← BitVec.sub_eq_add_neg]
      simp only [size'', size', Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, top,
        fun j a b => by simp [put_apply, a, b]⟩

/-- The policy flag for unknown key types is clear. -/
theorem upgrade (code : Linked p m) (bit : q 13 &&& 1048576#64 = 0#64) :
    CheckedArrives p ⟨here + 319, q, f, m, fs⟩ (fun t =>
      t.pc = here + 928 ∧ t.fsBase = fs ∧ t.mem = m ∧ ∀ j, j ≠ 13 → t.regs j = q j) := by
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  x86_walk code ex code [bit]
  simp (config := { decide := true }) only [↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, fun j a => by simp [put_apply, a]⟩

/-- The return to the caller with `v` in RAX and the memory `mem`. -/
def Back (m : Memory) (sp fs : Word) (g : Nat → Word) (v : Word) (mem : Memory) (t : State) :
    Prop :=
  t.pc = readLE m (sp + 184#64) 8 ∧ t.fsBase = fs ∧ t.mem = mem ∧ t.regs 4 = sp + 192#64 ∧
    t.regs 0 = v ∧ ∀ j ∈ calleeSaved, t.regs j = g j

/-- The epilogue returns to the caller. -/
theorem leave {g : Nat → Word} (code : Linked p m) (room : Room p sp) (top : q 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (saved : Slots m sp (bodySaved g (readLE m (fs + 40#64) 8)))
    (link : (readLE m (sp + 184#64) 8).toNat < 2 ^ 47) :
    CheckedArrives p ⟨here + 605, q, f, m, fs⟩ (Back m sp fs g (q 0) m) := by
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  simp only [Slots, bodySaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨guard, s3, s5, s12, s13, s14, s15⟩ := saved
  x86_walk code ex room [top, guard, s3, s5, s12, s13, s14, s15, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, by simp [put_apply], by simp [put_apply], by simp [calleeSaved, put_apply]⟩

-- The walk of both failure paths unfolds many stores and needs more time.
set_option maxHeartbeats 800000 in
/-- A failure stores its number and returns false. -/
theorem fail {off num : Word} {g : Nat → Word} (code : Linked p m) (room : Room p sp)
    (top : q 4 = sp) (which : off = 800 ∨ off = 864)
    (number : num = if off = 800 then 48 else 28) (errAt : q 14 = err) (some : err ≠ 0)
    (write : UserSpan p.writable err 4)
    (away : DisjointRead err 4 (sp - BitVec.ofNat 64 65536) 65720)
    (linkAway : DisjointRead err 4 (sp + 184#64) 8)
    (guardAway : DisjointRead err 4 (fs + 40#64) 8) (tls : UserSpan p.readable (fs + 40#64) 8)
    (saved : Slots m sp (bodySaved g (readLE m (fs + 40#64) 8)))
    (link : (readLE m (sp + 184#64) 8).toNat < 2 ^ 47) :
    CheckedArrives p ⟨here + off, q, f, m, fs⟩ (Back m sp fs g 0 (storeLE 4 m err num)) := by
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  simp only [Slots, bodySaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨guard, s3, s5, s12, s13, s14, s15⟩ := saved
  have ne : (err == 0#64) = false := beq_eq_false_iff_ne.mpr some
  rcases which with rfl | rfl
  all_goals
    subst number
    x86_walk code ex room [top, errAt, ne, Bool.false_eq_true, ↓reduceIte,
      StackReads.beyondTop away, guardAway.read_store, guard, s3, s5, s12, s13, s14, s15,
      beq_self_eq_true, Bool.not_true]
    have back : ∀ x : Word, readLE (storeLE 4 m err x) (sp + 184#64) 8 =
        readLE m (sp + 184#64) 8 := fun x => linkAway.read_store m x
    exact ⟨(back _).symm ▸ link, back _, rfl, rfl, by simp [put_apply], by simp [put_apply],
      by simp [calleeSaved, put_apply]⟩

/-- The other sites return true. -/
theorem one {g : Nat → Word} (code : Linked p m) (room : Room p sp) (top : q 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (saved : Slots m sp (bodySaved g (readLE m (fs + 40#64) 8)))
    (link : (readLE m (sp + 184#64) 8).toNat < 2 ^ 47) :
    CheckedArrives p ⟨here + 928, q, f, m, fs⟩ (Back m sp fs g 1 m) := by
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  simp only [Slots, bodySaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨guard, s3, s5, s12, s13, s14, s15⟩ := saved
  x86_walk code ex room [top, guard, s3, s5, s12, s13, s14, s15, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, by simp [put_apply], by simp [put_apply], by simp [calleeSaved, put_apply]⟩

/-- The tail call of CheckSchnorrSignature with the six arguments in place. -/
def Tail (m : Memory) (sp fs checker : Word) (q g : Nat → Word) (t : State) : Prop :=
  t.pc = readLE m (readLE m checker 8 + 8#64) 8 ∧ t.fsBase = fs ∧
    t.mem = storeLE 8 (storeLE 8 m (sp + 200#64) (q 14)) (sp + 192#64) (q 8) ∧
    t.regs 4 = sp + 184#64 ∧ t.regs 7 = checker ∧ t.regs 6 = q 6 ∧ t.regs 2 = q 2 - q 6 ∧
    t.regs 1 = q 1 ∧ t.regs 8 = 32 ∧ (t.regs 9).truncate 32 = 3 ∧
    ∀ j ∈ calleeSaved, t.regs j = g j

/-- A 32-byte key with a signature leads to the Schnorr check. -/
theorem tail {g : Nat → Word} (code : Linked p m) (room : Room p sp) (top : q 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (saved : Slots m sp (bodySaved g (readLE m (fs + 40#64) 8)))
    (a192 : UserSpan p.writable (sp + 192#64) 8) (a200 : UserSpan p.writable (sp + 200#64) 8)
    (cr : UserSpan p.readable checker 8) (tr : UserSpan p.readable (readLE m checker 8 + 8#64) 8)
    (at0 : readLE m sp 8 = checker)
    (method : (readLE m (readLE m checker 8 + 8#64) 8).toNat < 2 ^ 47) :
    CheckedArrives p ⟨here + 202, q, f, m, fs⟩ (Tail m sp fs checker q g) := by
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  simp only [Slots, bodySaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨guard, s3, s5, s12, s13, s14, s15⟩ := saved
  x86_walk code ex room [top, at0, guard, s3, s5, s12, s13, s14, s15, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨method, _, .refl, rfl, rfl, rfl, by simp [put_apply], by simp [put_apply],
    by simp [put_apply], by simp [put_apply, BitVec.sub_eq_add_neg], by simp [put_apply],
    by simp [put_apply], by simp [put_apply], by simp [calleeSaved, put_apply]⟩

end BtcLean.Impl.ISA.X86.TapCheckSig
