import BtcLean.Impl.ISA.RV64.TapCheckSigRequest
import BtcLean.Impl.ISA.X86.TapCheckSigReference

/-!
  # RV64 EvalChecksig in tapscript

  The helper either returns at once or ends with the tail call of the
  Schnorr check. It returns false with a status for a signature beyond the
  budget and for an empty key. It returns true for an empty signature and
  for a key of unknown type. The answer is the one of the x86-64 helper.

  Checked claims:
  * `run`: from the entry to the return or to the tail call. The answer
    and the memory are those of `answer` and `charged`.
-/

namespace BtcLean.Impl.ISA.RV64.TapCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.TapCheckSig (answer Tails)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (Slots)

set_option maxRecDepth 65536

/-- The memory after the result byte and the budget are written. -/
def charged (m : Memory) (E : HelperCall) (exec : Word) (sig : List UInt8) (weight : Int) :
    Memory :=
  if sig = [] then storeLE 1 m E.out 0
  else storeLE 8 (storeLE 1 m E.out 1) (exec + 80#64) (BitVec.ofInt 64 weight - 50#64)

/-- What the helper leaves in the state `t`: the tail call, or the return
with the answer. The memory `m` has the helper's own stores to its stack. -/
def Outcome (u : State) (E : HelperCall) (exec sigAt keyAt target : Word) (sig key : List UInt8)
    (weight : Int) (t : State) : Prop :=
  ∃ m, Changes (spots E.sp [(120#64, 120)]) u.mem m ∧
    if Tails sig key weight then
      CallSite (E.sp + 240#64) E.g target t ∧ t.regs 1 = E.back ∧
        t.mem = charged m E exec sig weight ∧ t.regs 10 = E.checker ∧ t.regs 11 = sigAt ∧
        t.regs 12 = word sig.length ∧ t.regs 13 = keyAt ∧ t.regs 14 = 32 ∧ t.regs 15 = 3 ∧
        t.regs 16 = exec ∧ t.regs 17 = E.err
    else match answer sig key weight with
      | .error n => CallSite (E.sp + 240#64) E.g E.back t ∧ t.regs 10 = 0 ∧
        t.mem = storeLE 4 (charged m E exec sig weight) E.err n
      | .ok _ => CallSite (E.sp + 240#64) E.g E.back t ∧ t.regs 10 = 1 ∧
        t.mem = charged m E exec sig weight

variable {p : Permissions} {u : State} {E : HelperCall} {exec sigAt keyAt table target guard : Word}
  {sig key : List UInt8} {weight : Int}

/-- The budget goes negative exactly when it is below 50. -/
private theorem negative (range : 0 ≤ weight ∧ weight < 2 ^ 63) :
    (BitVec.ofInt 64 weight - 50#64).toInt < 0 ↔ weight < 50 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le range.1
  have small : n < 2 ^ 63 := by omega
  rw [BitVec.ofInt_natCast, BitVec.toInt_neg_iff, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- The saved words survive a store outside the stack. -/
private theorem slots_store {M : Memory} {a x : Word} {k : Nat}
    (h : Slots M E.sp (helperSaved E.g guard E.back))
    (away : DisjointRead a k (low E) (65536 + 240)) :
    Slots (storeLE k M a x) E.sp (helperSaved E.g guard E.back) := by
  have fit : ∀ v ∈ helperSaved E.g guard E.back,
      (v.1 + BitVec.ofNat 64 65536).toNat + 8 ≤ 65536 + 240 := by
    simp only [helperSaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    decide
  intro v mem
  rw [X86.StackReads.beyondTop away v.1 le_rfl (fit v mem)]
  exact h v mem

/-- The helper's stores to its stack lie in its stack range. -/
private theorem own_stack {M m : Memory} (keep : Changes (spots E.sp [(120#64, 120)]) M m)
    {a : Word} {n : Nat} (far : DisjointRead (low E) (65536 + 240) a n) :
    readLE m a n = readLE M a n := by
  have part : Part (E.sp + 120#64, 120) (low E, 65536 + 240) := by
    have := Part.at_ (s := (low E, 65536 + 240)) 65656#64 120 (by simp)
    rwa [show low E + 65656#64 = E.sp + 120#64 by simp only [low]; bv_omega] at this
  have wide : Changes [(low E, 65536 + 240)] M m :=
    keep.parts fun q mem => ⟨_, List.mem_singleton_self _, by
      simp only [spots, List.map_cons, List.map_nil, List.mem_singleton] at mem
      exact mem ▸ part⟩
  exact wide.read (Clear.single far)

/-- From the entry of EvalChecksig in tapscript to its return or to the tail
call of the Schnorr check. -/
theorem run (r : Request p u E exec sigAt keyAt table target guard sig key weight) :
    CheckedArrives p u (Outcome u E exec sigAt keyAt target sig key weight) := by
  obtain ⟨pc0, R, M⟩ := u
  have pc := r.pc
  dsimp only at pc
  subst pc
  rw [show (⟨helperEntry, R, M⟩ : State) = ⟨helperEntry + 0, R, M⟩ from
    congrArg (fun x => (⟨x, R, M⟩ : State)) (BitVec.add_zero helperEntry).symm]
  have sigSmall : sig.length < 2 ^ 30 := by have := r.sigSmall; omega
  have keySmall : key.length < 2 ^ 30 := by have := r.keySmall; omega
  obtain ⟨t1, path1, m1, keep1, saves1, mem1, pc1, r11, r12, hold1⟩ := tapEnter r.linked r.room
    r.top r.kept r.link r.seen r.sigArg r.keyArg r.execArg r.flagsArg r.checkerArg r.versionArg
    r.errArg r.errRead r.outArg r.outRead r.sigRead.1 r.sigRead.2 r.sigAway.1 r.sigAway.2
    r.sigFirst r.sigLast sigSmall r.outWrite
  obtain ⟨top1, gp1, tp1, -, -, -, -, -, -, cell1, -, -, -⟩ := hold1.all
  have linked1 : Linked p t1.mem := r.linked.trace path1
  have leave {s : State} (pc : s.pc = helperEntry + 440) (linked : Linked p s.mem)
      (same : ∀ j ∈ [2, 3, 4, 20], s.regs j = t1.regs j) (canary : readLE s.mem E.cell 8 = guard)
      (saves : Slots s.mem E.sp (helperSaved E.g guard E.back)) :
      CheckedArrives p s (fun t => CallSite (E.sp + 240#64) E.g E.back t ∧ t.mem = s.mem ∧
        t.regs 10 = s.regs 8) := by
    obtain ⟨pcS, q, mS⟩ := s
    dsimp only at pc linked same canary saves ⊢
    subst pc
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at same
    exact leaveFrame linked r.room (same.1.trans top1) (same.2.1.trans gp1)
      (same.2.2.1.trans tp1) (same.2.2.2.trans cell1) r.seen.read canary saves r.even
  have through {a : Word} {n : Nat} (far : DisjointRead (low E) (65536 + 240) a n) :
      readLE m1 a n = readLE M a n := own_stack keep1 far
  have canary1 (x : Word) : readLE (storeLE 1 m1 E.out x) E.cell 8 = guard :=
    (r.guardFar.1.read_store _ x).trans ((through r.seen.gap).trans r.seen.value)
  have saves1' (x : Word) : Slots (storeLE 1 m1 E.out x) E.sp (helperSaved E.g guard E.back) :=
    slots_store saves1 r.outStack
  have key1 (x : Word) : readLE (storeLE 1 m1 E.out x) E.key 8 = keyAt :=
    (r.keyFar.1.2.1.read_store _ x).trans ((through r.keyFar.1.1).trans r.keyFirst)
  have key2 (x : Word) : readLE (storeLE 1 m1 E.out x) (E.key + 8#64) 8 = keyAt + word key.length :=
    (r.keyFar.2.2.1.read_store _ x).trans ((through r.keyFar.2.1).trans r.keyLast)
  by_cases none : sig = []
  · have zero : sig.length = 0 := by simp [none]
    simp only [zero, ↓reduceIte] at pc1 mem1
    have notTail : ¬Tails sig key weight := fun h => h.1 none
    obtain ⟨pcT, q1, mT⟩ := t1
    dsimp only at pc1 mem1 linked1 path1 r11 r12 hold1 leave
    subst pc1 mem1
    obtain ⟨t2, path2, pc2, same2, r82, mem2⟩ := tapEmpty linked1 hold1 r.keyRead.1 r.keyRead.2
      (key1 0) (key2 0) keySmall r.errSome r.errWrite
    have linked2 : Linked p t2.mem := linked1.trace path2
    have same2' : ∀ j ∈ [2, 3, 4, 20], t2.regs j = q1 j := same2
    by_cases noKey : key = []
    · have kz : key.length = 0 := by simp [noKey]
      simp only [kz, ↓reduceIte] at r82 mem2
      obtain ⟨t3, path3, site3, mem3, r103⟩ := leave pc2 linked2 same2'
        (by rw [mem2]; exact (r.guardFar.2.2.read_store _ _).trans (canary1 0))
        (by rw [mem2]; exact slots_store (saves1' 0) r.errStack)
      refine ⟨t3, path1.trans (path2.trans path3), m1, keep1, ?_⟩
      simp only [notTail, ↓reduceIte]
      rw [show answer sig key weight = .error 28 by simp [answer, none, noKey]]
      refine ⟨site3, by rw [r103, r82]; rfl, by rw [mem3, mem2]; simp [charged, none]⟩
    · have kz : key.length ≠ 0 := by simpa using noKey
      simp only [kz, ↓reduceIte] at r82 mem2
      obtain ⟨t3, path3, site3, mem3, r103⟩ := leave pc2 linked2 same2'
        (by rw [mem2]; exact canary1 0) (by rw [mem2]; exact saves1' 0)
      refine ⟨t3, path1.trans (path2.trans path3), m1, keep1, ?_⟩
      simp only [notTail, ↓reduceIte]
      rw [show answer sig key weight = .ok false by simp [answer, none, noKey]]
      refine ⟨site3, by rw [r103, r82]; rfl, by rw [mem3, mem2]; simp [charged, none]⟩
  · have nz : sig.length ≠ 0 := by simpa using none
    simp only [nz, ↓reduceIte] at pc1 mem1
    obtain ⟨pcT, q1, mT⟩ := t1
    dsimp only at pc1 mem1 linked1 path1 r11 r12 hold1 leave
    subst pc1 mem1
    have init1 : readLE (storeLE 1 m1 E.out 1) (exec + 74#64) 1 ≠ 0 := by
      rw [(r.initFar.2.read_store _ _).trans (through r.initFar.1)]
      exact r.init
    have budget1 : readLE (storeLE 1 m1 E.out 1) (exec + 80#64) 8 = BitVec.ofInt 64 weight :=
      (r.budgetFar.2.read_store _ _).trans ((through r.budgetFar.1).trans r.budget)
    obtain ⟨t2, path2, same2, state2⟩ := tapCharge linked1 hold1 r.initRead init1 r.budgetArea.1
      r.budgetArea.2 budget1 r.errSome r.errWrite
    have linked2 : Linked p t2.mem := linked1.trace path2
    have same2' : ∀ j ∈ [2, 3, 4, 20], t2.regs j = q1 j := same2
    set y := BitVec.ofInt 64 weight - 50#64 with y_eq
    have canary2 : readLE (storeLE 8 (storeLE 1 m1 E.out 1) (exec + 80#64) y) E.cell 8 = guard :=
      (r.guardFar.2.1.read_store _ _).trans (canary1 1)
    have saves2 : Slots (storeLE 8 (storeLE 1 m1 E.out 1) (exec + 80#64) y) E.sp
        (helperSaved E.g guard E.back) :=
      slots_store (saves1' 1) r.budgetStack
    have charged1 : charged m1 E exec sig weight =
        storeLE 8 (storeLE 1 m1 E.out 1) (exec + 80#64) y := by
      simp [charged, none, y_eq]
    by_cases low : weight < 50
    · have neg : y.toInt < 0 := (negative r.weightRange).mpr low
      simp only [neg, ↓reduceIte] at state2
      obtain ⟨pc2, r82, mem2⟩ := state2
      have notTail : ¬Tails sig key weight := fun h => by omega
      obtain ⟨t3, path3, site3, mem3, r103⟩ := leave pc2 linked2 same2'
        (by rw [mem2]; exact (r.guardFar.2.2.read_store _ _).trans canary2)
        (by rw [mem2]; exact slots_store saves2 r.errStack)
      refine ⟨t3, path1.trans (path2.trans path3), m1, keep1, ?_⟩
      simp only [notTail, ↓reduceIte]
      rw [show answer sig key weight = .error 48 by simp [answer, none, low]]
      exact ⟨site3, by rw [r103, r82]; rfl, by rw [mem3, mem2, charged1]; rfl⟩
    · have pos : ¬y.toInt < 0 := fun h => low ((negative r.weightRange).mp h)
      simp only [pos, ↓reduceIte] at state2
      obtain ⟨pc2, mem2, hold2, r112, r122⟩ := state2
      obtain ⟨pcU, q2, mU⟩ := t2
      dsimp only at pc2 mem2 hold2 r112 r122 linked2 path2 same2'
      subst pc2 mem2
      have far2 {a : Word} {n : Nat} (far : Far E exec a n) :
          readLE (storeLE 8 (storeLE 1 m1 E.out 1) (exec + 80#64) y) a n = readLE M a n :=
        (far.2.2.read_store _ _).trans ((far.2.1.read_store _ _).trans (through far.1))
      obtain ⟨t3, path3, same3, state3⟩ := tapKey linked2 hold2 r.keyRead.1 r.keyRead.2
        ((far2 r.keyFar.1).trans r.keyFirst) ((far2 r.keyFar.2).trans r.keyLast) keySmall
        r.errSome r.errWrite
      have linked3 : Linked p t3.mem := linked2.trace path3
      by_cases wide : key.length = 32
      · simp only [wide, ↓reduceIte] at state3
        obtain ⟨pc3, mem3, r133, hold3, r113, r123⟩ := state3
        have tails : Tails sig key weight := ⟨none, by omega, wide⟩
        obtain ⟨pcV, q3, mV⟩ := t3
        dsimp only at pc3 mem3 r133 hold3 r113 r123 linked3 path3 same3
        subst pc3 mem3
        have g3 : q3 3 = E.g 3 := (same3 3 (by simp)).trans ((same2' 3 (by simp)).trans gp1)
        have g4 : q3 4 = E.g 4 := (same3 4 (by simp)).trans ((same2' 4 (by simp)).trans tp1)
        obtain ⟨t4, path4, site4, link4, mem4, a0, a1, a2, a3, a4, a5, a6, a7⟩ := tapTail linked3
          r.room hold3 g3 g4 r.seen.read canary2 saves2 r.methodRead
          ((far2 r.methodFar).trans r.method) r.entryRead ((far2 r.entryFar).trans r.entry)
          r.targetEven
        refine ⟨t4, path1.trans (path2.trans (path3.trans path4)), m1, keep1, ?_⟩
        rw [ite_eq_left tails]
        refine ⟨site4, link4, by rw [mem4, charged1]; rfl, a0, by rw [a1, r113, r112, r11],
          by rw [a2, r123, r113, r122, r112, r12, r11]; bv_omega, by
          rw [a3, r133], a4, a5, a6, a7⟩
      · simp only [wide, ↓reduceIte] at state3
        obtain ⟨pc3, r83, mem3⟩ := state3
        have notTail : ¬Tails sig key weight := fun h => wide h.2.2
        have same3' : ∀ j ∈ [2, 3, 4, 20], t3.regs j = q1 j := fun j mem =>
          (same3 j mem).trans (same2' j mem)
        by_cases noKey : key = []
        · have kz : key.length = 0 := by simp [noKey]
          simp only [kz, ↓reduceIte] at r83 mem3
          obtain ⟨t4, path4, site4, mem4, r104⟩ := leave pc3 linked3 same3'
            (by rw [mem3]; exact (r.guardFar.2.2.read_store _ _).trans canary2)
            (by rw [mem3]; exact slots_store saves2 r.errStack)
          refine ⟨t4, path1.trans (path2.trans (path3.trans path4)), m1, keep1, ?_⟩
          simp only [notTail, ↓reduceIte]
          rw [show answer sig key weight = .error 28 by simp [answer, none, low, noKey]]
          exact ⟨site4, by rw [r104, r83]; rfl, by rw [mem4, mem3, charged1]; rfl⟩
        · have kz : key.length ≠ 0 := by simpa using noKey
          simp only [kz, ↓reduceIte] at r83 mem3
          obtain ⟨t4, path4, site4, mem4, r104⟩ := leave pc3 linked3 same3'
            (by rw [mem3]; exact canary2) (by rw [mem3]; exact saves2)
          refine ⟨t4, path1.trans (path2.trans (path3.trans path4)), m1, keep1, ?_⟩
          simp only [notTail, ↓reduceIte]
          rw [show answer sig key weight = .ok true by simp [answer, none, low, noKey]]
          exact ⟨site4, by rw [r104, r83]; rfl, by rw [mem4, mem3, charged1]; rfl⟩

end BtcLean.Impl.ISA.RV64.TapCheckSig
