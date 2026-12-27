import BtcLean.Impl.ISA.RV64.CoreEvalAround
import BtcLean.Impl.ISA.RV64.CoreEvalTapSchnorr
import BtcLean.Impl.ISA.RV64.TapCheckSigRun

/-!
  # A signature check of a tapscript inside EvalScript on RV64

  CHECKSIG calls EvalChecksig, which decides the budget and the key type
  and passes the signature on to the Schnorr check of the checker. This
  module puts the proofs of the two calls together. The state of the
  interpreter survives both calls, and the execution data holds the new
  budget.

  Checked claims:
  * `Stage.tapCheck`: the call returns the reference answer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open BtcLean.Script (Context ExecState CheckContext)
open BtcLean.Script.Interpreter (checkSignature codeSeparatorPosition)
open BtcLean.Secp256k1 (Point)
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row second : StackRow} {o back : Word} {i j : Nat}

/-- A change inside one of the places before the tail call. -/
private theorem into {rs : List (Word × Nat)} {a b : Memory} (E : EvalCall) (o : Word)
    (h : Changes rs a b) (sub : ∀ r ∈ rs, r ∈ tailRanges E o) : Changes (tailRanges E o) a b :=
  h.parts fun r mem => ⟨r, sub r mem, .refl⟩

/-- The stores of the helper before its answer. -/
theorem charged_tail {M : Memory} {u : Memory} {g : Nat → Word} {sigAt keyAt : Word}
    {flags : Script.Flags} (sig : List UInt8) (weight : Int)
    (keep : Changes (spots (helperSp E) [(120#64, 120)]) u M) :
    Changes (tailRanges E o) u
      (TapCheckSig.charged M (tapCall E cell sigAt keyAt flags o back g) E.exec sig weight) := by
  rw [helperSaved_spots] at keep
  have entered := into E o keep (by simp [tailRanges])
  unfold TapCheckSig.charged
  split
  · exact entered.trans (into E o storeLE_changes (by simp [tailRanges, tapCall]))
  · exact (entered.trans (into E o storeLE_changes (by simp [tailRanges, tapCall]))).trans
      (into E o storeLE_changes (by simp [tailRanges]))

/-- The budget less 50 as a word. -/
private theorem ofInt_less (w : Int) : BitVec.ofInt 64 (w - 50) = BitVec.ofInt 64 w - 50#64 := by
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_sub, BitVec.toInt_ofInt]

/-- The frame of the helper and the result byte are apart from the budget. -/
private theorem budget_apart (exec : EvalExec S E) (tap : E.version = 3#64) (place : OutSlot o) :
    Apart (E.sp + 18446744073709551496#64, 120) (E.exec + 80#64, 8) ∧
      Apart (E.sp + o, 1) (E.exec + 80#64, 8) := by
  have away := (execPart exec tap 80#64 8 (by decide)).2
  exact ⟨away.mono (helperSaved_part.trans helperPart), away.mono (outFrame place)⟩

/-- The helper leaves the budget of the reference. -/
theorem charged_budget (exec : EvalExec S E) (tap : E.version = 3#64) (place : OutSlot o)
    {weight : Int} {M u : Memory} {g : Nat → Word} {sigAt keyAt : Word} {flags : Script.Flags}
    (sig : List UInt8) (keep : Changes (spots (helperSp E) [(120#64, 120)]) u M)
    (budget : readLE u (E.exec + 80#64) 8 = BitVec.ofInt 64 weight) :
    readLE (TapCheckSig.charged M (tapCall E cell sigAt keyAt flags o back g) E.exec sig weight)
      (E.exec + 80#64) 8 = BitVec.ofInt 64 (X86.TapCheckSig.budgetAfter sig weight) := by
  obtain ⟨frame, outGap⟩ := budget_apart exec tap place
  rw [helperSaved_spots] at keep
  unfold TapCheckSig.charged X86.TapCheckSig.budgetAfter
  dsimp only [tapCall]
  split
  · rw [storeLE_changes.read (Clear.single outGap.reads), keep.read (Clear.single frame.reads),
      budget]
  · rw [Scan.read_eight, ofInt_less]

/-- It leaves the result byte. -/
theorem charged_byte (exec : EvalExec S E) (tap : E.version = 3#64) (place : OutSlot o)
    {weight : Int} {M : Memory} {g : Nat → Word} {sigAt keyAt : Word} {flags : Script.Flags}
    (sig : List UInt8) :
    readLE (TapCheckSig.charged M (tapCall E cell sigAt keyAt flags o back g) E.exec sig weight)
      (E.sp + o) 1 = if sig = [] then 0#64 else 1#64 := by
  have outGap := (budget_apart exec tap place).2
  unfold TapCheckSig.charged
  split
  · simp [readLE, storeLE, tapCall]
  · rw [storeLE_changes.read (Clear.single outGap.symm.reads)]
    simp [readLE, storeLE, tapCall]

/-- A read of four stored bytes gives the low half of the word. -/
private theorem read_four (m : Memory) (a w : Word) :
    readLE (storeLE 4 m a w) a 4 = (w.truncate 32).zeroExtend 64 := by
  have addr (i : Nat) : (a + BitVec.ofNat 64 i - a) = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- An error of the helper is one of two numbers. -/
private theorem answer_small {sig key : List UInt8} {weight : Int} {e : Word}
    (eq : X86.TapCheckSig.answer sig key weight = .error e) : e = 48 ∨ e = 28 := by
  unfold X86.TapCheckSig.answer at eq
  split at eq
  · cases eq; exact .inl rfl
  · split at eq
    · cases eq; exact .inr rfl
    · cases eq

/-- The places that the Schnorr check writes. -/
private theorem schnorr_cases {verdict : Except Script.SpendError Unit} {r : Word × Nat}
    {idle : List (Word × Nat)}
    (mem : r ∈ SchnorrVerdict.report E.err verdict ++ (outputCache E.exec ++ idle) ++
      [(schnorrSp E + CheckSchnorr.block.1, CheckSchnorr.block.2)]) :
    r = (E.err, 4) ∨ r = (E.exec + 88#64, 32) ∨ r = (E.exec + 120#64, 1) ∨
      r = (schnorrSp E + CheckSchnorr.block.1, CheckSchnorr.block.2) ∨ r ∈ idle := by
  simp only [List.mem_append, outputCache, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with (mem | (mem | mem) | mem) | mem
  · left
    unfold SchnorrVerdict.report at mem
    split at mem
    · simp at mem
    · split at mem
      · simp at mem
      · exact List.mem_singleton.mp mem
  · exact .inr (.inl mem)
  · exact .inr (.inr (.inl mem))
  · exact .inr (.inr (.inr (.inr mem)))
  · exact .inr (.inr (.inr (.inl mem)))

/-- The call of EvalChecksig in a tapscript returns the reference answer. The
execution data then holds the new budget. -/
theorem Stage.tapCheck {table tx cache : Word} {ctx : CheckContext} {c : Context}
    {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {P : SchnorrPlaces}
    {input : TxIn} {output : TxOut} {annex : Option (List UInt8)} {leaf : Hash256}
    {s : ExecState} {u : State} {post : State → Prop}
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (exec : EvalExec S E) (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode)
    (held : ExecHeld start u.mem E.exec E.single s)
    (weight : 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 63)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (hi : i < rows.length) (hj : j < rows.length) (si : rows[i] = second) (sj : rows[j] = row)
    (place : OutSlot o) (even : back.toNat % 2 = 0)
    (pc : u.pc = helperEntry) (top : u.regs 2 = E.sp) (link : u.regs 1 = back)
    (r10 : u.regs 10 = out + word (24 * i)) (r11 : u.regs 11 = out + word (24 * j))
    (r14 : u.regs 14 = E.exec) (r15 : u.regs 15 = E.flags) (r16 : u.regs 16 = E.checker)
    (r17 : u.regs 17 = E.version) (errAt : readLE u.mem E.sp 8 = E.err)
    (outAt : readLE u.mem (E.sp + 8#64) 8 = E.sp + o)
    (next : ∀ v returned, CallSite E.sp u.regs back v →
      v.regs 10 = (if returned then 1 else 0) →
      H.Quiet (callRanges E o) u.mem v.mem →
      (∀ e, checkSignature c s second.bytes row.bytes = .error e →
        returned = false ∧ readLE v.mem E.err 4 = word (Spend.statusCode e).toNat) →
      (∀ bit s', checkSignature c s second.bytes row.bytes = .ok (bit, s') →
        returned = true ∧ readLE v.mem (E.sp + o) 1 = (if bit then 1#64 else 0#64) ∧
        s' = { s with
          validationWeight := X86.TapCheckSig.budgetAfter second.bytes s.validationWeight }) →
      ExecHeld start v.mem E.exec E.single
        { s with
          validationWeight := X86.TapCheckSig.budgetAfter second.bytes s.validationWeight } →
      Stage H S base start E mine k v.mem n old room last out cap rows [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := around.fixed
  have tap3 : E.version = 3#64 := by rw [around.versionArg, tap]; rfl
  have req := tapRequest fixed exec tap3 around.flagsArg objects held weight h hi hj si sj place
    even pc top link r10 r11 r14 r15 r16 r17 errAt outAt
  refine Served.block (TapCheckSig.run req) fun t outcome => ?_
  have widen {rs : List (Word × Nat)} (sub : ∀ r ∈ rs, ∃ q ∈ callRanges E o, Part r q)
      {a b : Memory} (keep : Changes rs a b) : Changes (callRanges E o) a b := keep.parts sub
  have fromTail : ∀ r ∈ tailRanges E o, ∃ q ∈ callRanges E o, Part r q :=
    fun r mem => tail_call mem
  have ours : ∀ r ∈ callRanges E o, H.Owned u.mem r.1 r.2 := fun r mem =>
    h.work.owned ⟨S, List.mem_cons_self, callRanges_part fixed exec tap3 place mem⟩
  have size121 : E.execSize = 121 := ite_eq_left tap3
  have execOut := exec.apart
  have execErr := exec.err tap3
  rw [size121] at execOut execErr
  obtain ⟨M, keepM, outcome⟩ := outcome
  have charged := charged_tail (E := E) (o := o) (cell := cell) (back := back) (g := u.regs)
    (sigAt := out + word (24 * i)) (keyAt := out + word (24 * j)) (flags := c.flags)
    second.bytes s.validationWeight keepM
  have budget := charged_budget (cell := cell) (back := back) (g := u.regs)
    (sigAt := out + word (24 * i)) (keyAt := out + word (24 * j)) (flags := c.flags)
    exec tap3 place second.bytes keepM held.budget
  have byte := charged_byte (cell := cell) (back := back) (g := u.regs) (M := M)
    (sigAt := out + word (24 * i)) (keyAt := out + word (24 * j)) (flags := c.flags)
    (weight := s.validationWeight) exec tap3 place second.bytes
  by_cases tails : X86.TapCheckSig.Tails second.bytes row.bytes s.validationWeight
  · rw [ite_eq_left tails] at outcome
    obtain ⟨full, big, size⟩ := tails
    obtain ⟨siteT, linkT, memT, thisT, sigT, lenT, keyT, keyLenT, versionT, execT, errT⟩ :=
      outcome
    have after : X86.TapCheckSig.budgetAfter second.bytes s.validationWeight =
        s.validationWeight - 50 := ite_eq_right full
    rw [← memT] at charged budget byte
    rw [after] at budget
    have heldT := tailHeld exec tap3 place held charged budget
    have allT := widen fromTail charged
    have hT := h.tapChanges fixed exec tap3 place (.changes allT ours)
    have topT : t.regs 2 = E.sp := siteT.top.trans (BitVec.sub_add_cancel _ _)
    have r := schnorrRequest (P := P) (leaf := leaf) fixed exec tap3 objects hT hi hj si sj heldT
      siteT.pc topT (by rw [linkT]; exact even_link even) (thisT.trans rfl) sigT lenT keyT keyLenT
      versionT execT (errT.trans rfl) size
    refine (CheckSchnorr.checkSchnorrSignature around.services.sha objects.curve
      around.services.faithful r).bind fun v reply => ?_
    obtain ⟨pcV, topV, keptV, result, stored, given, memV⟩ := reply
    have op1 := hT.operand fixed hi (Part.refl (r := S))
    rw [si] at op1
    have op2 := hT.operand fixed hj (Part.refl (r := S))
    rw [sj] at op2
    have keyData : argument t.mem row.ptr 32#64 = row.bytes := by
      have := op2.data
      rw [size] at this
      exact this
    change v.regs 10 = if (ctx.checkSchnorrSignature annex
      (some (tapExtension leaf { s with validationWeight := s.validationWeight - 50 }))
      (argument t.mem second.ptr (word second.bytes.length)) (argument t.mem row.ptr 32#64)).isOk
      then 1 else 0 at result
    dsimp only [tapPlaces, SchnorrPlaces.spare] at stored memV given
    rw [op1.data, keyData] at result
    have ref := X86.TapCheckSig.tails_answer (s := s) (sc := ctx.spendChecker) (annex := annex)
      (leaf := leaf) tap objects.checker ⟨full, big, size⟩
    rw [Script.CheckContext.spendChecker_checkSchnorr] at ref
    have extEq : tapExtension leaf { s with validationWeight := s.validationWeight - 50 } =
        { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition s } := rfl
    rw [extEq] at result stored memV given
    rw [op1.data, keyData] at stored memV
    generalize ctx.checkSchnorrSignature annex
      (some { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition s })
      second.bytes row.bytes = verdict at result stored memV ref
    have blockHelper := schnorrBlock_part (E := E)
    have blockOut : Apart (schnorrSp E + CheckSchnorr.block.1, CheckSchnorr.block.2)
        (E.exec, 121) := execOut.mono (blockHelper.trans helperPart)
    have cacheIn (o : Word) (i : Nat) (fit : o.toNat + i ≤ 121) :
        Part (E.exec + o, i) (E.exec, 121) := Part.at_ (s := (E.exec, 121)) o i fit
    have hidden := objects.spend.kind.hidden
    have execOwn : H.Owned t.mem E.exec 121 :=
      hT.work.owned (r := (E.exec, 121)) ⟨S, List.mem_cons_self, size121 ▸ exec.inside⟩
    have schnorrSub : ∀ r ∈ SchnorrVerdict.report E.err verdict ++
        (outputCache E.exec ++ P.idle) ++
        [(schnorrSp E + CheckSchnorr.block.1, CheckSchnorr.block.2)],
        ∃ q ∈ callRanges E o ++ P.idle, Part r q := by
      intro r mem
      rcases schnorr_cases mem with rfl | rfl | rfl | rfl | own
      · exact ⟨_, by simp [callRanges], .refl⟩
      · exact ⟨(E.exec, 121), by simp [callRanges], cacheIn 88#64 32 (by decide)⟩
      · exact ⟨(E.exec, 121), by simp [callRanges], cacheIn 120#64 1 (by decide)⟩
      · exact ⟨_, by simp [callRanges], blockHelper⟩
      · exact ⟨r, List.mem_append_right _ own, .refl⟩
    have keepV : H.Quiet (callRanges E o) u.mem v.mem :=
      hidden.quiet ((allT.mono fun _ => List.mem_append_left _).trans (memV.parts schnorrSub)) ours
    have readV (o : Word) (i : Nat) (fit : o.toNat + i ≤ 121)
        (one : SlotsApart (88#64, 32) (o, i)) (two : SlotsApart (120#64, 1) (o, i)) :
        readLE v.mem (E.exec + o) i = readLE t.mem (E.exec + o) i := by
      refine memV.read (Clear.apart (r := (E.exec + o, i)) fun q mem => ?_)
      rcases schnorr_cases mem with rfl | rfl | rfl | rfl | own
      · exact execErr.symm.mono_right (cacheIn o i fit)
      · exact one.spots
      · exact two.spots
      · exact blockOut.mono_right (cacheIn o i fit)
      · exact (hidden.apart (r := (E.exec, 121)) execOwn own).mono_right (cacheIn o i fit)
    have siteV : CallSite E.sp u.regs back v :=
      ⟨pcV.trans (linkT.trans rfl), topV.trans topT,
        fun j mem => (keptV j mem).trans (siteT.kept j mem)⟩
    refine next v verdict.isOk siteV result keepV (fun e eq => ?_) (fun bit s' eq => ?_)
      ?_ (h.tapChanges fixed exec tap3 place keepV)
    · rw [ref] at eq
      cases verdict with
      | ok _ => cases eq
      | error e0 =>
        cases eq
        exact ⟨rfl, (stored e0 rfl fixed.errSome).trans (X86.TapCheckSig.number_status e0)⟩
    · rw [ref] at eq
      cases verdict with
      | error _ => cases eq
      | ok _ =>
        cases eq
        refine ⟨rfl, ?_, by rw [after]⟩
        have outRange : Part (E.sp + o, 1) E.range := outFrame place
        have outOwn : H.Owned t.mem (E.sp + o) 1 := hT.work.owned (r := (E.sp + o, 1))
          ⟨S, List.mem_cons_self, outRange.trans fixed.frame.inside⟩
        have outClear : Clear (SchnorrVerdict.report E.err (.ok ()) ++
            (outputCache E.exec ++ P.idle) ++
            [(schnorrSp E + CheckSchnorr.block.1, CheckSchnorr.block.2)]) (E.sp + o) 1 := by
          refine Clear.apart (r := (E.sp + o, 1)) fun q mem => ?_
          rcases schnorr_cases mem with rfl | rfl | rfl | rfl | own
          · exact (fixed.errApart.mono outRange).symm
          · exact (execOut.mono outRange).symm.mono (cacheIn 88#64 32 (by decide))
          · exact (execOut.mono outRange).symm.mono (cacheIn 120#64 1 (by decide))
          · exact ((outHelper place).mono_right blockHelper).symm
          · exact hidden.apart (r := (E.sp + o, 1)) outOwn own
        rw [memV.read outClear, byte, ite_eq_right full]
        rfl
    · rw [after]
      refine heldT.stores memV (fun r mem => ?_) ?_ ?_ ?_
      · rcases schnorr_cases mem with rfl | rfl | rfl | rfl | own
        · exact .inl execErr.symm
        · have k := Part.at_ (s := (E.exec + 80#64, 41)) 8#64 32
            (by decide : (8#64).toNat + 32 ≤ 41)
          rw [BitVec.add_assoc] at k
          exact .inr (.inr k)
        · have k := Part.at_ (s := (E.exec + 80#64, 41)) 40#64 1
            (by decide : (40#64).toNat + 1 ≤ 41)
          rw [BitVec.add_assoc] at k
          exact .inr (.inr k)
        · exact .inl blockOut
        · exact .inl (hidden.apart (r := (E.exec, 121)) execOwn own)
      · exact (readV 36#64 4 (by decide) (by decide) (by decide)).trans heldT.separator
      · exact (readV 80#64 8 (by decide) (by decide) (by decide)).trans heldT.budget
      · intro hash some
        rw [objects.single] at some
        split at some
        · rename_i lt
          cases some
          exact given.single lt
        · cases some
  · simp only [tails, ↓reduceIte] at outcome
    have refAns {nn : Word} := X86.TapCheckSig.answer_error (c := c) (s := s)
      (sig := second.bytes) (key := row.bytes) (n := nn) tap tails
    have refOk {b : Bool} := X86.TapCheckSig.answer_ok (c := c) (s := s) (sig := second.bytes)
      (key := row.bytes) (bit := b) tap tails
    have siteOf {q : State} (site : CallSite (helperSp E + 240#64) u.regs back q) :
        CallSite E.sp u.regs back q :=
      ⟨site.pc, site.top.trans (BitVec.sub_add_cancel _ _), site.kept⟩
    cases ans : X86.TapCheckSig.answer second.bytes row.bytes s.validationWeight with
    | error e =>
      rw [ans] at outcome
      obtain ⟨site, r10T, memT⟩ := outcome
      obtain ⟨e', eq', code⟩ := refAns ans
      have errIn : ∃ q ∈ callRanges E o, Part (E.err, 4) q := ⟨_, by simp [callRanges], .refl⟩
      have keepT : Changes (callRanges E o) u.mem t.mem := by
        rw [memT]
        exact (widen fromTail charged).trans (widen (List.forall_mem_singleton.mpr errIn)
          (storeLE_changes (a := E.err)))
      have heldT : ExecHeld start t.mem E.exec E.single { s with
          validationWeight := X86.TapCheckSig.budgetAfter second.bytes s.validationWeight } := by
        rw [memT]
        exact (tailHeld exec tap3 place held charged budget).changes
          (storeLE_changes (a := E.err) (n := 4) (v := e)) (List.forall_mem_singleton.mpr
            execErr.symm)
      refine next t false (siteOf site) (by rw [r10T]; rfl) (.changes keepT ours)
        (fun e0 eq => ⟨rfl, ?_⟩)
        (fun bit s' eq => by rw [eq'] at eq; cases eq) heldT
        (h.tapChanges fixed exec tap3 place (.changes keepT ours))
      rw [eq'] at eq
      cases eq
      rw [memT]
      change readLE (storeLE 4 _ E.err e) E.err 4 = _
      rw [read_four, code]
      rcases answer_small ans with rfl | rfl <;> decide
    | ok b =>
      rw [ans] at outcome
      obtain ⟨site, r10T, memT⟩ := outcome
      have ref := refOk ans
      rw [← memT] at charged budget
      have bit : b = decide (second.bytes ≠ []) := by
        unfold X86.TapCheckSig.answer at ans
        split at ans
        · cases ans
        · split at ans
          · cases ans
          · cases ans; rfl
      have all := widen fromTail charged
      refine next t true (siteOf site) (by rw [r10T]; rfl) (.changes all ours)
        (fun e0 eq => by rw [ref] at eq; cases eq) (fun bit' s' eq => ?_)
        (tailHeld exec tap3 place held charged budget) (h.tapChanges fixed exec tap3 place
          (.changes all ours))
      rw [ref] at eq
      cases eq
      refine ⟨rfl, ?_, rfl⟩
      rw [memT, byte, bit]
      by_cases none : second.bytes = [] <;> simp [none]

end BtcLean.Impl.ISA.RV64.CoreEval
