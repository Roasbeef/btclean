import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.X86.Machine
import RattleFinality
import X86.Insn.Instr

/-!
  # The same conditional branch in btclean and Rattle

  The linked slices are inputs to two decoders. We run the btclean
  instructions and Rattle's dispatch with the architectural RIP advanced
  past each instruction. The comparison overwrites all flags used by
  the branch. A taken branch checks its target and emits a fence request.

  Checked claims:
  * Each defined comparison test agrees for arbitrary 32-bit and 64-bit operands.
  * Both btcd length checks and the Core capacity test select the same next PC.
  * The taken targets satisfy both the 48-bit and 57-bit canonical address checks.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem compared {k : Nat} (a b : BitVec (k+1)) (f : _root_.X86.Flags) :
    (compareFlags a b f).cf = a.ult b ∧
    ((compareFlags a b f).sf != (compareFlags a b f).of) = a.slt b := by
  have top := BitVec.getLsbD_add_add_bool (Nat.lt_succ_self k) a (~~~b) true
  rw [show BitVec.ofBool true = 1#1 by rfl,
    BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (by decide)] at top
  rw [BitVec.add_assoc, ← BitVec.neg_eq_not_add, ← BitVec.sub_eq_add_neg] at top
  simp only [compareFlags, subFlags, resultFlags, Bits.msb, Bits.bit,
    BitVec.slt_eq_not_carry, BitVec.ult_eq_not_carry, BitVec.carry_succ,
    BitVec.msb_eq_getLsbD_last, Nat.add_sub_cancel, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_xor, BitVec.getLsbD_not, Nat.lt_succ_self, decide_true, Bool.true_and] at *
  rw [top]
  cases a.getLsbD k <;> cases b.getLsbD k <;> cases BitVec.carry k a (~~~b) true <;> decide

/-- The low register at the width used by this comparison. -/
def narrow (w : Bool) (a : BitVec 64) : BitVec ((if w then 63 else 31) + 1) :=
  a.setWidth _

private theorem narrow_nat (w : Bool) (a : BitVec 64) :
    (resize w a).toNat = (narrow w a).toNat := by
  cases w
  · exact BitVec.toNat_setWidth_of_le (w := 32) (w' := 64) (by decide)
  · simp [resize, narrow]

private theorem narrow_signed (w : Bool) (a : BitVec 64) :
    signedValue w a = (narrow w a).toInt := by
  cases w <;> simp [signedValue, narrow]

private theorem narrow_sub (w : Bool) (a b : BitVec 64) :
    narrow w (a - b) = narrow w a - narrow w b := by
  have bound : (if w then 63 else 31) + 1 ≤ 64 := by cases w <;> decide
  unfold narrow
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ bound,
    BitVec.setWidth_neg_of_le bound, BitVec.sub_eq_add_neg]

private theorem equal_signed (w : Bool) (a b : BitVec 64) :
    (resize w a == resize w b) = decide (signedValue w a = signedValue w b) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, narrow_signed, narrow_signed, BitVec.toInt_inj,
    ← BitVec.toNat_inj, narrow_nat, narrow_nat, BitVec.toNat_inj]

private theorem zero_compare {n : Nat} (a b : BitVec n) (f : _root_.X86.Flags) :
    (compareFlags a b f).zf = decide (a.toInt = b.toInt) := by
  change (a - b == 0#n) = _
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add, decide_eq_true_eq, BitVec.toInt_inj]

private theorem sign_compare {n : Nat} (a b : BitVec n) (f : _root_.X86.Flags) :
    (compareFlags a b f).sf = decide ((a - b).toInt < 0) := by
  rw [← BitVec.msb_eq_toInt, BitVec.msb_eq_getLsbD_last]
  rfl

private theorem outcomes (w : Bool) (a b : BitVec 64) (f : _root_.X86.Flags) (c : Cond)
    (cf : f.cf = decide ((resize w a).toNat < (resize w b).toNat))
    (zf : f.zf = decide (signedValue w a = signedValue w b))
    (sf : f.sf = decide (signedValue w (a - b) < 0))
    (lt : (f.sf != f.of) = decide (signedValue w a < signedValue w b)) :
    ∀ take, (Flags.compare w a b).test (Encode.condCode c) = some take →
      c.holds f = take := by
  have ge : (f.sf == f.of) = decide (signedValue w b ≤ signedValue w a) := by
    rw [show (f.sf == f.of) = (!(f.sf != f.of)) by cases f.sf <;> cases f.of <;> rfl,
      lt, ← decide_not]
    simp only [Int.not_lt]
  cases c <;> intro take step <;>
    simp only [Flags.test, Flags.below, Flags.zero, Flags.sign, Encode.condCode, equal_signed,
      Option.map_some, bind, Option.bind, pure, Option.some.injEq] at step <;>
    first | contradiction | (subst take; simp only [Cond.holds, lt, ge, cf, zf])
  all_goals try rw [sf]
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp
    omega

/-- Every condition that btclean defines after CMP has the same truth
value on the flags that Rattle computes from the two operands. -/
theorem compare_test (wide : Bool) (a b : BitVec 64) (f : _root_.X86.Flags) (c : Cond)
    (take : Bool) (h : (Flags.compare wide a b).test (Encode.condCode c) = some take) :
    c.holds (compareFlags (narrow wide a) (narrow wide b) f) = take := by
  have pair := compared (narrow wide a) (narrow wide b) f
  refine outcomes wide a b _ c ?_ ?_ ?_ ?_ take h
  · rw [narrow_nat, narrow_nat, pair.1]
    rfl
  · rw [narrow_signed, narrow_signed, zero_compare]
  · rw [narrow_signed, narrow_sub, sign_compare]
  · rw [narrow_signed, narrow_signed, pair.2, BitVec.slt_eq_decide]

private def compareOp (wide : Bool) (g : Gpr) (x : BitVec 64) : Instr :=
  if wide then .arithmetic (.cmp .b64 (.reg (.low g) (.imm x)))
  else .arithmetic (.cmp .b32 (.reg (.low g) (.imm (x.truncate 32))))

private theorem dispatch_compare (wide : Bool) (g : Gpr) (x : BitVec 64)
    (cpu : CpuModel) (r : Regs) (ip : BitVec 64) :
    (compareOp wide g x).dispatch ⟨cpu, r⟩ { r with rip := ip } =
      .ret ((), { r with
        rip := ip
        flags := compareFlags (narrow wide (r.gpr.get g)) (narrow wide x) r.flags }) := by
  cases wide <;> rfl

private theorem take_branch (c : Cond) (disp : BitVec 64) (cpu : CpuModel) (r : Regs)
    (ip : BitVec 64) :
    (Branch.jcc c .b64 disp).taken ⟨cpu, r⟩ { r with rip := ip } =
      .ret (c.holds r.flags, { r with rip := ip }) := rfl

private theorem linear (r : Regs) (ip : BitVec 64)
    (mode : r.mode = .long64) (canon : Segmentation.canonical r ip = true) :
    Segmentation.linear r .cs ip 1 .execute = .ret ip := by
  have long : r.in64BitMode = true := by rw [Regs.in64BitMode, mode]; rfl
  have start : Segmentation.start r .cs ip = ip := by
    rw [Segmentation.start, Regs.addressWidth, long]
    change ((0 : BitVec 64) + ip) = ip
    simp
  rw [Segmentation.linear, mode]
  change Segmentation.checked r .cs (Segmentation.start r .cs ip) 1 = _
  rw [start, Segmentation.checked, Segmentation.canonicalRange]
  change (if Segmentation.canonical r ip && Segmentation.canonical r (ip + 0) then _ else _) = _
  simp [canon]

/-- A request-free computation passes its value and registers to the continuation. -/
theorem bind_ret {α β : Type} {m : Sem α} {e : Sem.Env} {r s : Regs} {x : α}
    (k : α → Sem β) (h : m e r = .ret (x, s)) : (m >>= k) e r = k x e s := by
  change Prog.bind (m e r) _ = _
  rw [h]
  rfl

/-- A canonical instruction pointer in long mode is its own code address. -/
theorem code_address (e : Sem.Env) (r : Regs) (ip : BitVec 64)
    (mode : r.mode = .long64) (canon : Segmentation.canonical r ip = true) :
    Sem.linearAddress .cs ip 1 .execute e r = .ret (ip, r) := by
  unfold Sem.linearAddress
  rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl)]
  rw [linear r ip mode canon]
  rfl

/-- In long mode a jump to a canonical address issues the instruction fence
and installs that address as RIP. -/
theorem jump_user (e : Sem.Env) (r : Regs) (ip : BitVec 64)
    (mode : r.mode = .long64) (canon : Segmentation.canonical r ip = true) :
    Sem.jump ip e r =
      .ask (.fence .discardRewritten) (fun _ => .ret ((), { r with rip := ip })) := by
  have ok : Sem.checkTarget ip e r = .ret ((), r) := by
    unfold Sem.checkTarget Sem.void
    rw [bind_ret _ (code_address e r ip mode canon)]
    rfl
  unfold Sem.jump
  rw [bind_ret _ ok]
  rfl

/-- A conditional jump in long mode either falls through or issues the
instruction-stream fence and jumps to its canonical target. -/
theorem dispatch_jcc (c : Cond) (disp : BitVec 64)
    (cpu : CpuModel) (r : Regs) (after : BitVec 64)
    (mode : r.mode = .long64)
    (canon : c.holds r.flags → Segmentation.canonical r (after + disp) = true) :
    (Instr.branch (.jcc c .b64 disp)).dispatch ⟨cpu, r⟩ { r with rip := after } =
      if c.holds r.flags then
        .ask (.fence .discardRewritten) (fun _ => .ret ((), { r with rip := after + disp }))
      else .ret ((), { r with rip := after }) := by
  let e : Sem.Env := ⟨cpu, r⟩
  let s := { r with rip := after }
  change jumpIf (c.holds r.flags) .b64 disp e s = _
  have long : s.in64BitMode = true := by
    change r.in64BitMode = true
    rw [Regs.in64BitMode, mode]
    rfl
  cases step : c.holds r.flags with
  | false => rfl
  | true =>
    unfold jumpIf
    rw [bind_ret _ (show Sem.regs e s = .ret (s, s) by rfl)]
    rw [long]
    exact jump_user e s (after + disp) mode (canon step)

private def checkPair (first second : Instruction) (a b : Instr)
    (after : BitVec 64) : Bool :=
  match b with
  | .branch (.jcc c .b64 disp) =>
    let cc := Encode.condCode c
    (canonicalAt 48 (after + disp) && canonicalAt 57 (after + disp)) &&
      decide (second = .jcc cc (BitVec.toInt disp)) &&
      ((Flags.compare true 0 0).test cc).isSome &&
      match a with
      | .arithmetic (.cmp .b32 (.reg (.low g) (.imm x))) =>
        decide (g.number < 16 ∧ first = .cmp false (.reg g.number) (.imm (x.signExtend 64)))
      | .arithmetic (.cmp .b64 (.reg (.low g) (.imm x))) =>
        decide (g.number < 16 ∧ first = .cmp true (.reg g.number) (.imm x))
      | _ => false
  | _ => false

private theorem supported {c : Cond}
    (h : ((Flags.compare true 0 0).test (Encode.condCode c)).isSome)
    (w : Bool) (a b : BitVec 64) : ∃ take,
      (Flags.compare w a b).test (Encode.condCode c) = some take := by
  cases c <;> first | contradiction | exact ⟨_, rfl⟩

/-- Starting at the same address with the same 16 GPRs in long mode, the
two dispatches yield the same branch direction and destination. Rattle
also emits its instruction-stream fence on the taken path. -/
def SameDecision (pc : BitVec 64) (first second : Instruction) (a b : Instr) (n m : Nat) : Prop :=
  ∀ (s : State) (r : Regs) (cpu : CpuModel), s.pc = pc → r.mode = .long64 →
    (∀ g : Gpr, g.number < 16 → r.gpr.get g = s.regs g.number) →
    let next := s.pc + BitVec.ofNat 64 n
    let after := next + BitVec.ofNat 64 m
    ∃ t u q c disp take,
      execute first n s = some t ∧
      execute second m t = some u ∧
      a.dispatch ⟨cpu, { r with rip := s.pc }⟩ { r with rip := next } = .ret ((), q) ∧
      b = .branch (.jcc c .b64 disp) ∧
      (Branch.jcc c .b64 disp).taken ⟨cpu, q⟩ { q with rip := after } =
        .ret (take, { q with rip := after }) ∧
      u.pc = (if take then after + disp else after) ∧
      b.dispatch ⟨cpu, q⟩ { q with rip := after } =
        if take then
          .ask (.fence .discardRewritten) (fun _ => .ret ((), { q with rip := u.pc }))
        else .ret ((), { q with rip := u.pc })

private theorem same (pc : BitVec 64) (w : Bool) (g : Gpr) (x : BitVec 64)
    (c : Cond) (disp : BitVec 64) (n m : Nat)
    (low : g.number < 16)
    (target : let ip := pc + BitVec.ofNat 64 n + BitVec.ofNat 64 m + disp
              canonicalAt 48 ip = true ∧ canonicalAt 57 ip = true)
    (h : ((Flags.compare true 0 0).test (Encode.condCode c)).isSome) :
    SameDecision pc (.cmp w (.reg g.number) (.imm x)) (.jcc (Encode.condCode c) disp.toInt)
      (compareOp w g x) (.branch (.jcc c .b64 disp)) n m := by
  intro s r cpu eq mode agree next after
  subst pc
  obtain ⟨take, step⟩ := supported h w (s.regs g.number) x
  have result := compare_test w (s.regs g.number) x r.flags c take step
  rw [← agree g low] at result
  let f := Flags.compare w (s.regs g.number) x
  let t : State := { s with pc := next, flags := f }
  let u : State := { t with pc := if take then after + disp else after }
  let q := { r with
    rip := next
    flags := compareFlags (narrow w (r.gpr.get g)) (narrow w x) r.flags }
  change c.holds q.flags = take at result
  have ok : Segmentation.canonical q (after + disp) = true := by
    unfold Segmentation.canonical Cr4.linearBits
    split
    · exact target.2
    exact target.1
  refine ⟨t, u, q, c, disp, take, rfl, ?_, ?_, rfl, ?_, rfl, ?_⟩
  · change (do
      let take ← f.test (Encode.condCode c)
      return { t with pc := if take then after + BitVec.ofInt 64 disp.toInt else after }) = some u
    change f.test (Encode.condCode c) = some take at step
    rw [step, BitVec.ofInt_toInt]
    rfl
  · exact dispatch_compare w g x cpu { r with rip := s.pc } next
  · rw [take_branch, result]
  rw [dispatch_jcc c disp cpu q after mode (fun _ => ok), result]
  cases take <;> rfl

private theorem checkPair_sound {first second : Instruction} {a b : Instr}
    (pc : BitVec 64) (n m : Nat)
    (ok : checkPair first second a b (pc + BitVec.ofNat 64 n + BitVec.ofNat 64 m)) :
    SameDecision pc first second a b n m := by
  unfold checkPair at ok
  split at ok
  · rename_i c disp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨target, rfl⟩, cc⟩, op⟩ := ok
    split at op
    · rename_i g x
      obtain ⟨low, eq⟩ := of_decide_eq_true op
      subst first
      have sx : (x.signExtend 64).truncate 32 = x := by
        apply BitVec.eq_of_getElem_eq
        intro i hi
        simp [BitVec.getElem_signExtend, Size.bits, hi, show i < 64 by omega]
      have h := same pc false g (x.signExtend 64) c disp n m low target cc
      simpa only [compareOp, Bool.false_eq_true, ite_false, sx] using h
    · obtain ⟨low, eq⟩ := of_decide_eq_true op
      subst first
      exact same pc true _ _ _ _ n m low target cc
    · contradiction
  · contradiction

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open _root_.X86.Decode (Dialect)

/-- Decode adjacent instructions and submit both exact byte slices to Rattle. -/
def readPair (d : Dialect) (code : Array (BitVec 8)) (off : Nat) :
    Option (Instruction × Instruction × Instr × Instr × Nat × Nat) := do
  let (first, n) ← decodeAt code off
  let (second, m) ← decodeAt code (off + n)
  let a ← decodeBytes d (code.extract off (off + n)).toList
  let b ← decodeBytes d (code.extract (off + n) (off + n + m)).toList
  return (first, second, a, b, n, m)

/-- The two decoded instructions at this offset agree on the next program counter. -/
def LinkedDecision (d : Dialect) (base : BitVec 64) (code : Array (BitVec 8)) (off : Nat) : Prop :=
  ∃ i j a b n m, readPair d code off = some (i, j, a, b, n, m) ∧
    SameDecision (base + BitVec.ofNat 64 off) i j a b n m

private def checked (d : Dialect) (base : BitVec 64) (code : Array (BitVec 8)) (off : Nat) : Bool :=
  match readPair d code off with
  | some (i, j, a, b, n, m) =>
    checkPair i j a b (base + BitVec.ofNat 64 off + BitVec.ofNat 64 n + BitVec.ofNat 64 m)
  | none => false

private theorem linked {d : Dialect} {base : BitVec 64} {code : Array (BitVec 8)} {off : Nat}
    (h : checked d base code off) : LinkedDecision d base code off := by
  unfold checked at h
  split at h
  · exact ⟨_, _, _, _, _, _, by assumption, checkPair_sound _ _ _ h⟩
  · contradiction

/-- The Intel and AMD dialects both establish the linked decision. -/
def BothDecisions (base : BitVec 64) (code : Array (BitVec 8)) (off : Nat) : Prop :=
  LinkedDecision intel base code off ∧ LinkedDecision amd base code off

set_option maxRecDepth 131072
set_option maxHeartbeats 3000000

/-- Both btcd DER length branches have the same next PC in each model. -/
theorem btcd_length :
    BothDecisions btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding 47 ∧
    BothDecisions btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding 64 := by
  constructor <;> constructor <;> apply linked <;> decide +kernel

/-- The Core capacity branch has the same next PC in each model. -/
theorem core_capacity :
    BothDecisions coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript 124 := by
  constructor <;> apply linked <;> decide +kernel

/-- The decoded comparison and jump have the specified operands. -/
def readsAs (code : Array (BitVec 8)) (off : Nat) (wide : Bool)
    (g : Nat) (value : BitVec 64) (cc : Nat) (disp : Int) : Bool :=
  match readPair intel code off with
  | some (i, j, _, _, _, _) => decide (i = .cmp wide (.reg g) (.imm value) ∧ j = .jcc cc disp)
  | none => false

/-- The three checks still name the signed bounds 8 and 72 in RCX
and the unsigned bound 28 in EAX, with their linked displacements. -/
theorem operands :
    readsAs btcdAMD64CheckSignatureEncoding 47 true 1 8 12 0x4a8 ∧
    readsAs btcdAMD64CheckSignatureEncoding 64 true 1 72 15 0x457 ∧
    readsAs coreAMD64BuildSignatureScript 124 false 0 28 7 0x15b := by
  decide +kernel

-- btclean slot 16 belongs to XMM0. It cannot stand for an APX register.
example : checkPair (.cmp true (.reg 16) (.imm 8)) (.jcc 12 0)
    (compareOp true .r16 8) (.branch (.jcc .less .b64 0)) 0 = false := by decide +kernel

-- Inverting JL is legal machine code. It must fail the expected-branch check.
example :
    let changed := btcdAMD64CheckSignatureEncoding.set! 52 0x8d
    readsAs changed 47 true 1 8 12 0x4a8 = false ∧
      readsAs changed 47 true 1 8 13 0x4a8 = true ∧
      checked intel btcdAMD64CheckSignatureEncodingBase changed 47 = true := by
  decide +kernel

#assert_axioms compare_test
#assert_axioms code_address
#assert_axioms jump_user
#assert_axioms dispatch_jcc
#assert_axioms btcd_length
#assert_axioms core_capacity
#assert_axioms operands

end BtcLean.Impl.ISA.X86.Rattle
