import BtcLean.Impl.ISA.X86.CheckSigHelper
import BtcLean.Impl.ISA.X86.TapCheckSigCode
import BtcLean.Impl.ISA.X86.TapCheckSigEnter
import BtcLean.Impl.ISA.X86.TapCheckSigRequest

/-!
  # x86-64 EvalChecksig in tapscript

  The helper either returns at once or ends with the tail call of the
  Schnorr check. It returns false with a status for a signature beyond the
  budget and for an empty key. It returns true for an empty signature and
  for a key of unknown type.

  Checked claims:
  * `run`: from the entry to the return or to the tail call. The answer
    and the memory are those of `answer` and `charged`.
-/

namespace BtcLean.Impl.ISA.X86.TapCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig (Linked Room here entered entered_changes entered_saved
  stackRange bodySaved)

set_option maxRecDepth 65536

/-- The status number of a failure, or whether the signature has bytes. -/
def answer (sig key : List UInt8) (weight : Int) : Except Word Bool :=
  if sig ≠ [] ∧ weight < 50 then .error 48 else if key = [] then .error 28 else .ok (sig ≠ [])

/-- The Schnorr check follows. -/
abbrev Tails (sig key : List UInt8) (weight : Int) : Prop :=
  sig ≠ [] ∧ 50 ≤ weight ∧ key.length = 32

/-- The memory after the result byte and the budget are written. -/
def charged (m : Memory) (sp fs out exec : Word) (r : Nat → Word) (sig : List UInt8)
    (weight : Int) : Memory :=
  if sig = [] then storeLE 1 (entered m sp fs r) out 0
  else
    storeLE 8 (storeLE 1 (entered m sp fs r) out 1) (exec + 80#64) (BitVec.ofInt 64 weight - 50#64)

/-- The state of the tail call. -/
structure TailAt (m : Memory) (sp fs checker target sigAt keyAt exec err : Word) (n : Nat)
    (g : Nat → Word) (t : State) : Prop where
  /-- The Schnorr check of the checker. -/
  pc : t.pc = target
  /-- The thread segment. -/
  tls : t.fsBase = fs
  /-- The execution data and the status replace two arguments. -/
  mem : t.mem = storeLE 8 (storeLE 8 m (sp + 200#64) err) (sp + 192#64) exec
  /-- RSP addresses the return link. -/
  top : t.regs 4 = sp + 184#64
  /-- RDI is the checker. -/
  this : t.regs 7 = checker
  /-- RSI is the signature. -/
  sig : t.regs 6 = sigAt
  /-- RDX is its length. -/
  len : t.regs 2 = word n
  /-- RCX is the key. -/
  key : t.regs 1 = keyAt
  /-- R8 is its length. -/
  keyLen : t.regs 8 = 32
  /-- R9D is TAPSCRIPT. -/
  version : (t.regs 9).truncate 32 = 3
  /-- The caller's registers are back. -/
  kept : ∀ j ∈ calleeSaved, t.regs j = g j

/-- What the helper leaves in the state `t`: the tail call, or the return
with the answer. -/
def Outcome (u : State) (sp checker target sigAt keyAt exec err out : Word)
    (sig key : List UInt8) (weight : Int) (t : State) : Prop :=
  if Tails sig key weight then
    TailAt (charged u.mem sp u.fsBase out exec u.regs sig weight) sp u.fsBase checker target sigAt
      keyAt exec err sig.length u.regs t
  else match answer sig key weight with
    | .error n => Back u.mem sp u.fsBase u.regs 0
        (storeLE 4 (charged u.mem sp u.fsBase out exec u.regs sig weight) err n) t
    | .ok _ =>
      Back u.mem sp u.fsBase u.regs 1 (charged u.mem sp u.fsBase out exec u.regs sig weight) t

variable {p : Permissions} {u : State} {sp vecSig sigAt vecKey keyAt exec err out checker table
  target : Word} {flags : Script.Flags} {sig key : List UInt8} {weight : Int}

/-- The size of an operand is its length. -/
private theorem size_eq {a : Word} {n : Nat} : a + word n - a = word n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- The end of an operand is its start exactly when it has no bytes. -/
private theorem same_end {a : Word} {n : Nat} (small : n ≤ 520) : a + word n = a ↔ n = 0 := by
  constructor
  · intro eq
    have : word n = 0#64 := by
      have := congrArg (· - a) eq
      simpa only [size_eq, BitVec.sub_self] using this
    have := congrArg BitVec.toNat this
    simp [word] at this
    omega
  · rintro rfl
    simp [word]

/-- A short length is 32 exactly when its word is. -/
private theorem size_32 {n : Nat} (small : n ≤ 520) : word n = 32#64 ↔ n = 32 := by
  constructor
  · intro eq
    have := congrArg BitVec.toNat eq
    simp [word] at this
    omega
  · rintro rfl
    rfl

/-- The budget goes negative exactly when it is below 50. -/
private theorem negative (range : 0 ≤ weight ∧ weight < 2 ^ 63) :
    (BitVec.ofInt 64 weight - 50#64).toInt < 0 ↔ weight < 50 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le range.1
  have small : n < 2 ^ 63 := by omega
  rw [BitVec.ofInt_natCast, BitVec.toInt_neg_iff, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- The policy flag for unknown key types is never set. -/
private theorem upgradable (flags : Script.Flags) :
    Eval.Consensus.argument flags &&& 1048576#64 = 0#64 := by
  cases flags
  decide +revert +kernel

/-- The saved words survive a store outside the stack. -/
private theorem slots_store {M : Memory} {g : Nat → Word} {guard a x : Word} {k : Nat}
    (h : Slots M sp (bodySaved g guard))
    (away : DisjointRead a k (sp - BitVec.ofNat 64 65536) 65720) :
    Slots (storeLE k M a x) sp (bodySaved g guard) := by
  have fit : ∀ v ∈ bodySaved g guard, (v.1 + BitVec.ofNat 64 65536).toNat + 8 ≤ 65720 := by
    simp only [bodySaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    decide
  intro v mem
  rw [StackReads.beyondTop away v.1 le_rfl (fit v mem)]
  exact h v mem

/-- A return through a later memory with the same link. -/
private theorem Back.link {M m mem : Memory} {fs : Word} {g : Nat → Word} {v : Word} {t : State}
    (same : readLE M (sp + 184#64) 8 = readLE m (sp + 184#64) 8)
    (h : Back M sp fs g v mem t) : Back m sp fs g v mem t := by
  obtain ⟨pc, rest⟩ := h
  exact ⟨pc.trans same, rest⟩

/-- From the entry of EvalChecksig in tapscript to its return or to the tail
call of the Schnorr check. -/
theorem run (r : Request p u sp vecSig sigAt vecKey keyAt exec err out checker table target flags
      sig key weight) :
    CheckedArrives p u (Outcome u sp checker target sigAt keyAt exec err out sig key weight) := by
  have start : (⟨here + 0, u.regs, u.flags, u.mem, u.fsBase⟩ : State) = u := by
    obtain ⟨pc, regs, flags, mem, seg⟩ := u
    have : here + 0 = pc := (BitVec.add_zero here).trans r.pc.symm
    rw [this]
  unfold Outcome
  set M0 := entered u.mem sp u.fsBase u.regs with M0_eq
  have through (a : Word) (n : Nat) (away : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 a n) :
      readLE M0 a n = readLE u.mem a n :=
    (entered_changes u.mem sp u.fsBase u.regs).read (Clear.single away)
  have linkClear : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 (sp + 184#64) 8 := by
    have := Apart.behind (a := sp - 65536#64) (n := 8) (k := 65720) 65720#64 (by decide)
      (by decide)
    rw [show sp - 65536#64 + 65720#64 = sp + 184#64 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)] at this
    exact this.symm.reads
  obtain ⟨checker0, saved0⟩ := entered_saved u.mem sp u.fsBase u.regs
  rw [← M0_eq] at checker0 saved0
  have empty : (sigAt + word sig.length == sigAt) = decide (sig = []) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, same_end r.sigSmall,
      List.length_eq_zero_iff]
  have sig7 := r.sigArg
  obtain ⟨-, s1, path1, pc1, fs1, mem1, top1, r81, r21, r61, live1⟩ :=
    enter (r := u.regs) (f := u.flags) (fs := u.fsBase) r.linked r.room r.top r.tls r.guardFar.1
      r.versionArg r.errArg r.outArg (sig7 ▸ r.sigAway.1) (sig7 ▸ r.sigAway.2)
      (sig7 ▸ r.sigRead.1) (sig7 ▸ r.sigRead.2) (sig7 ▸ r.sigFirst) (sig7 ▸ r.sigLast) empty
      r.outWrite
  rw [start] at path1
  rw [calleeSaved_all] at live1
  obtain ⟨l3, l5, l12, l13, l14, l15⟩ := live1
  simp only [live] at l3 l5 l12 l13 l14 l15
  have read1 (a : Word) (n : Nat) (far : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 a n)
      (o : DisjointRead out 1 a n) (x : Word) :
      readLE (storeLE 1 M0 out x) a n = readLE u.mem a n :=
    (o.read_store M0 x).trans (through a n far)
  have read2 (a : Word) (n : Nat) (far : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 a n)
      (o : DisjointRead out 1 a n) (b : DisjointRead (exec + 80#64) 8 a n) (x y : Word) :
      readLE (storeLE 8 (storeLE 1 M0 out x) (exec + 80#64) y) a n = readLE u.mem a n :=
    (b.read_store _ y).trans (read1 a n far o x)
  have guard1 (x : Word) := read1 _ _ r.guardFar.1 r.guardFar.2.1 x
  have guard2 (x y : Word) := read2 _ _ r.guardFar.1 r.guardFar.2.1 r.guardFar.2.2 x y
  have link1 (x : Word) := read1 _ _ linkClear r.linkFar.1 x
  have link2 (x y : Word) : readLE (storeLE 8 (storeLE 1 M0 out x) (exec + 80#64) y) (sp + 184#64)
      8 = readLE u.mem (sp + 184#64) 8 := (r.linkFar.2.read_store _ y).trans (link1 x)
  have saved1 (x : Word) : Slots (storeLE 1 M0 out x) sp
      (bodySaved u.regs (readLE (storeLE 1 M0 out x) (u.fsBase + 40#64) 8)) := by
    rw [guard1]; exact slots_store saved0 r.outStack
  have saved2 (x y : Word) : Slots (storeLE 8 (storeLE 1 M0 out x) (exec + 80#64) y) sp
      (bodySaved u.regs (readLE (storeLE 8 (storeLE 1 M0 out x) (exec + 80#64) y)
        (u.fsBase + 40#64) 8)) := by
    rw [guard2]; exact slots_store (slots_store saved0 r.outStack) r.budgetStack
  have linked1 : Linked p s1.mem := r.linked.trace path1
  have key0 : readLE u.mem vecKey 8 = keyAt := r.keyFirst
  have key8 : readLE u.mem (vecKey + 8#64) 8 = keyAt + word key.length := r.keyLast
  have keyE : keyAt + word key.length = keyAt ↔ key = [] := by
    rw [same_end r.keySmall, List.length_eq_zero_iff]
  have key32 : keyAt + word key.length - keyAt = 32#64 ↔ key.length = 32 := by
    rw [size_eq, size_32 r.keySmall]
  have canonical : u.pc.toNat < 2 ^ 47 := by rw [r.pc]; decide
  by_cases none : sig = []
  · simp only [none, decide_true, ↓reduceIte] at pc1 mem1
    have notTail : ¬Tails sig key weight := fun h => h.1 none
    have ch : charged u.mem sp u.fsBase out exec u.regs sig weight = storeLE 1 M0 out 0 := by
      simp [charged, none, M0_eq]
    simp only [notTail, ↓reduceIte, ch]
    obtain ⟨pc', q, f1, m1, fs'⟩ := s1
    dsimp only at pc1 mem1 fs1 top1 l3 l5 l12 l13 l14 l15 linked1 path1
    subst pc1 mem1 fs1
    obtain ⟨-, s2, path2, pc2, fs2, mem2, top2, keep2⟩ := keyBefore (f := f1) (fs := u.fsBase)
      (kb := keyAt) (ke := keyAt + word key.length) linked1 top1
      (by rw [l12, r.keyArg]; exact r.keyRead.1) (by rw [l12, r.keyArg]; exact r.keyRead.2)
      (by rw [l12, r.keyArg, read1 _ _ r.keyFar.1.1 r.keyFar.1.2.1]; exact key0)
      (by rw [l12, r.keyArg, read1 _ _ r.keyFar.2.1 r.keyFar.2.2.1]; exact key8)
    have linked2 : Linked p s2.mem := linked1.trace path2
    have err2 : s2.regs 14 = err := (keep2 14 (by decide) (by decide)).trans l14
    obtain ⟨pc'', q2, f2, m2, fs''⟩ := s2
    dsimp only at pc2 fs2 mem2 top2 keep2 err2 linked2 path2
    subst fs2 mem2
    by_cases noKey : key = []
    · simp only [keyE.mpr noKey, ↓reduceIte] at pc2
      subst pc2
      obtain ⟨-, s3, path3, post⟩ := fail (off := 864) (num := 28) (g := u.regs) (f := f2)
        linked2 r.room top2 (.inr rfl) (by decide) err2 r.errSome r.errWrite r.errAway.1
        r.errAway.2.1 r.errAway.2.2 r.tls (saved1 0) ((link1 0).symm ▸ r.user)
      have ans : answer sig key weight = .error 28 := by simp [answer, none, noKey]
      simp only [ans]
      exact ⟨canonical, s3, path1.trans (path2.trans path3), Back.link (link1 0) post⟩
    · have full : ¬keyAt + word key.length = keyAt := fun h => noKey (keyE.mp h)
      simp only [full, ↓reduceIte] at pc2
      have ans : answer sig key weight = .ok false := by simp [answer, none, noKey]
      simp only [ans]
      by_cases size : key.length = 32
      · simp only [key32.mpr size, ↓reduceIte] at pc2
        subst pc2
        obtain ⟨-, s3, path3, post⟩ := one (g := u.regs) (f := f2) linked2 r.room top2 r.tls
          (saved1 0) ((link1 0).symm ▸ r.user)
        exact ⟨canonical, s3, path1.trans (path2.trans path3), Back.link (link1 0) post⟩
      · have other : ¬keyAt + word key.length - keyAt = 32#64 := fun h => size (key32.mp h)
        simp only [other, ↓reduceIte] at pc2
        subst pc2
        have bit : q2 13 &&& 1048576#64 = 0#64 := by
          rw [keep2 13 (by decide) (by decide), l13, r.flagsArg]
          exact upgradable flags
        obtain ⟨-, s3, path3, pc3, fs3, mem3, keep3⟩ := upgrade (f := f2) (fs := u.fsBase)
          linked2 bit
        have linked3 : Linked p s3.mem := linked2.trace path3
        obtain ⟨pc3', q3, f3, m3, fs3'⟩ := s3
        dsimp only at pc3 fs3 mem3 keep3 linked3 path3
        subst pc3 fs3 mem3
        obtain ⟨-, s4, path4, post⟩ := one (g := u.regs) (f := f3) linked3 r.room
          ((keep3 4 (by decide)).trans top2) r.tls (saved1 0) ((link1 0).symm ▸ r.user)
        exact ⟨canonical, s4, path1.trans (path2.trans (path3.trans path4)),
          Back.link (link1 0) post⟩
  · simp only [none, decide_false, Bool.false_eq_true, ↓reduceIte] at pc1 mem1
    have ch : charged u.mem sp u.fsBase out exec u.regs sig weight =
        storeLE 8 (storeLE 1 M0 out 1) (exec + 80#64) (BitVec.ofInt 64 weight - 50#64) := by
      simp [charged, none, M0_eq]
    simp only [ch]
    obtain ⟨pc', q, f1, m1, fs'⟩ := s1
    dsimp only at pc1 mem1 fs1 top1 r81 r21 r61 l3 l5 l12 l13 l14 l15 linked1 path1
    subst pc1 mem1 fs1
    obtain ⟨-, s2, path2, pc2, fs2, mem2, regs2⟩ := charge (f := f1) (fs := u.fsBase)
      (w0 := BitVec.ofInt 64 weight) linked1 (r81.trans r.execArg) r.initRead
      (by rw [read1 _ _ r.initFar.1 r.initFar.2]; exact r.init) r.budgetArea.1 r.budgetArea.2
      (by rw [read1 _ _ r.budgetFar.1 r.budgetFar.2]; exact r.budget)
    have linked2 : Linked p s2.mem := linked1.trace path2
    obtain ⟨pc'', q2, f2, m2, fs''⟩ := s2
    dsimp only at pc2 fs2 mem2 regs2 linked2 path2
    subst fs2 mem2 regs2
    set y := BitVec.ofInt 64 weight - 50#64
    by_cases low : weight < 50
    · have neg : y.toInt < 0 := (negative r.weightRange).mpr low
      simp only [neg, ↓reduceIte] at pc2
      subst pc2
      have notTail : ¬Tails sig key weight := fun h => by omega
      have ans : answer sig key weight = .error 48 := by simp [answer, none, low]
      simp only [notTail, ↓reduceIte, ans]
      obtain ⟨-, s3, path3, post⟩ := fail (off := 800) (num := 48) (g := u.regs) (f := f2)
        linked2 r.room top1 (.inl rfl) (by decide) l14 r.errSome r.errWrite r.errAway.1
        r.errAway.2.1 r.errAway.2.2 r.tls (saved2 1 y) ((link2 1 y).symm ▸ r.user)
      exact ⟨canonical, s3, path1.trans (path2.trans path3), Back.link (link2 1 y) post⟩
    · have neg : ¬y.toInt < 0 := fun h => low ((negative r.weightRange).mp h)
      simp only [neg, ↓reduceIte] at pc2
      subst pc2
      obtain ⟨-, s3, path3, pc3, fs3, mem3, top3, r13, keep3⟩ := keyAfter (f := f2)
        (fs := u.fsBase) (kb := keyAt) (ke := keyAt + word key.length) linked2 top1
        (by rw [l12, r.keyArg]; exact r.keyRead.1) (by rw [l12, r.keyArg]; exact r.keyRead.2)
        (by rw [l12, r.keyArg, read2 _ _ r.keyFar.1.1 r.keyFar.1.2.1 r.keyFar.1.2.2]; exact key0)
        (by rw [l12, r.keyArg, read2 _ _ r.keyFar.2.1 r.keyFar.2.2.1 r.keyFar.2.2.2]; exact key8)
      have linked3 : Linked p s3.mem := linked2.trace path3
      have err3 : s3.regs 14 = err := (keep3 14 (by decide) (by decide)).trans l14
      obtain ⟨pc3', q3, f3, m3, fs3'⟩ := s3
      dsimp only at pc3 fs3 mem3 top3 r13 keep3 err3 linked3 path3
      subst fs3 mem3
      by_cases noKey : key = []
      · simp only [keyE.mpr noKey, ↓reduceIte] at pc3
        subst pc3
        have notTail : ¬Tails sig key weight := fun h => by
          rw [noKey] at h; exact absurd h.2.2 (by decide)
        have ans : answer sig key weight = .error 28 := by simp [answer, low, noKey]
        simp only [notTail, ↓reduceIte, ans]
        obtain ⟨-, s4, path4, post⟩ := fail (off := 864) (num := 28) (g := u.regs) (f := f3)
          linked3 r.room top3 (.inr rfl) (by decide) err3 r.errSome r.errWrite r.errAway.1
          r.errAway.2.1 r.errAway.2.2 r.tls (saved2 1 y) ((link2 1 y).symm ▸ r.user)
        exact ⟨canonical, s4, path1.trans (path2.trans (path3.trans path4)),
          Back.link (link2 1 y) post⟩
      · have full : ¬keyAt + word key.length = keyAt := fun h => noKey (keyE.mp h)
        simp only [full, ↓reduceIte] at pc3
        by_cases size : key.length = 32
        · simp only [key32.mpr size, ↓reduceIte] at pc3
          subst pc3
          have tails : Tails sig key weight := ⟨none, by omega, size⟩
          simp only [ite_eq_left tails]
          have far0 : DisjointRead (exec + 80#64) 8 sp 8 ∧ DisjointRead out 1 sp 8 := by
            have one := r.budgetStack.field 65536 8 (by decide)
            have two := r.outStack.field 65536 8 (by decide)
            rw [show sp - BitVec.ofNat 64 65536 + BitVec.ofNat 64 65536 = sp from
              BitVec.sub_add_cancel _ _] at one two
            exact ⟨one, two⟩
          have at0 : readLE (storeLE 8 (storeLE 1 M0 out 1) (exec + 80#64) y) sp 8 = checker := by
            rw [far0.1.read_store, far0.2.read_store, checker0, r.checkerArg]
          have table3 : readLE (storeLE 8 (storeLE 1 M0 out 1) (exec + 80#64) y) checker 8 =
              table := (read2 _ _ r.methodFar.1 r.methodFar.2.1 r.methodFar.2.2 1 y).trans r.method
          have entry3 : readLE (storeLE 8 (storeLE 1 M0 out 1) (exec + 80#64) y) (table + 8#64) 8 =
              target := (read2 _ _ r.entryFar.1 r.entryFar.2.1 r.entryFar.2.2 1 y).trans r.entry
          obtain ⟨-, s4, path4, post⟩ := tail (g := u.regs) (f := f3) (checker := checker) linked3
            r.room top3 r.tls (saved2 1 y) r.args.1 r.args.2 r.methodRead
            (by rw [table3]; exact r.entryRead) at0 (by rw [table3, entry3]; exact r.targetUser)
          obtain ⟨pc4, fs4, mem4, top4, this4, sig4, len4, key4, keyLen4, version4, kept4⟩ := post
          refine ⟨canonical, s4, path1.trans (path2.trans (path3.trans path4)), ?_⟩
          refine ⟨by rw [pc4, table3, entry3], fs4, ?_, top4, this4, ?_, ?_, ?_, keyLen4,
            version4, kept4⟩
          · rw [mem4, err3, keep3 8 (by decide) (by decide), r81, r.execArg]
          · rw [sig4, keep3 6 (by decide) (by decide), r61]
          · rw [len4, keep3 2 (by decide) (by decide), keep3 6 (by decide) (by decide), r21, r61,
              size_eq]
          · rw [key4, r13]
        · have other : ¬keyAt + word key.length - keyAt = 32#64 := fun h => size (key32.mp h)
          simp only [other, ↓reduceIte] at pc3
          subst pc3
          have notTail : ¬Tails sig key weight := fun h => size h.2.2
          have ans : answer sig key weight = .ok true := by simp [answer, low, noKey, none]
          simp only [notTail, ↓reduceIte, ans]
          have bit : q3 13 &&& 1048576#64 = 0#64 := by
            rw [keep3 13 (by decide) (by decide), l13, r.flagsArg]
            exact upgradable flags
          obtain ⟨-, s4, path4, pc4, fs4, mem4, keep4⟩ := upgrade (f := f3) (fs := u.fsBase)
            linked3 bit
          have linked4 : Linked p s4.mem := linked3.trace path4
          obtain ⟨pc4', q4, f4, m4, fs4'⟩ := s4
          dsimp only at pc4 fs4 mem4 keep4 linked4 path4
          subst pc4 fs4 mem4
          obtain ⟨-, s5, path5, post⟩ := one (g := u.regs) (f := f4) linked4 r.room
            ((keep4 4 (by decide)).trans top3) r.tls (saved2 1 y) ((link2 1 y).symm ▸ r.user)
          exact ⟨canonical, s5, path1.trans (path2.trans (path3.trans (path4.trans path5))),
            Back.link (link2 1 y) post⟩

end BtcLean.Impl.ISA.X86.TapCheckSig
