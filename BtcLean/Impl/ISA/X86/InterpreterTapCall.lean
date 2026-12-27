import BtcLean.Impl.ISA.HeapQuiet
import BtcLean.Impl.ISA.X86.InterpreterAround
import BtcLean.Impl.ISA.X86.InterpreterTapSchnorr
import BtcLean.Impl.ISA.X86.TapCheckSigReference

/-!
  # A signature check of a tapscript inside EvalScript on x86-64

  CHECKSIG calls EvalChecksig, which decides the budget and the key type
  and passes the signature on to the Schnorr check of the checker. This
  module puts the proofs of the two calls together. The state of the
  interpreter survives both calls, and the execution data holds the new
  budget.

  Checked claims:
  * `Stage.tapChanges`: the stores of both calls keep the state.
  * `Stage.tapCheck`: the call returns the reference answer.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (stackRange span_part)
open BtcLean.Script (Context ExecState CheckContext)
open BtcLean.Script.Interpreter (checkSignature codeSeparatorPosition)
open BtcLean.Secp256k1 (Point)
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row second : StackRow} {temp : List (Word × Nat)} {o back : Word}
  {i j : Nat}

/-- The places that the check may write: the stack of the helper and of the
Schnorr check, the result byte, the execution data, two stack arguments and
the status. -/
def callRanges (E : EvalCall) (o : Word) : List (Word × Nat) :=
  [stackRange (helperSp E), (E.sp + o, 1), (E.exec, 121),
    (E.sp + 18446744073709551592#64, 8), (E.sp + 18446744073709551584#64, 8), (E.err, 4)]

/-- The places before the tail call are among them. -/
theorem tail_call {r : Word × Nat} (mem : r ∈ tailRanges E o) :
    ∃ q ∈ callRanges E o, Part r q := by
  simp only [tailRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, by simp [callRanges], .refl⟩
  · exact ⟨_, by simp [callRanges], .refl⟩
  · exact ⟨(E.exec, 121), by simp [callRanges], Part.at_ (s := (E.exec, 121)) 80#64 8
      (by decide : (80#64).toNat + 8 ≤ 121)⟩
  · exact ⟨_, by simp [callRanges], .refl⟩
  · exact ⟨_, by simp [callRanges], .refl⟩
  · exact ⟨_, by simp [callRanges], .refl⟩

/-- Each of these places lies on the shared stack and is apart from the
script stack, the frame variables of the state and the opcode. -/
private theorem call_facts (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (tap : E.version = 3#64) (place : OutSlot o) {r : Word × Nat} (mem : r ∈ callRanges E o) :
    Part r S ∧ Apart r (E.vec, 24) ∧ (∀ z ∈ spots E.sp stageSlots, Apart r z) ∧
      Apart r (E.sp + 180#64, 4) ∧ ∃ q ∈ E.ranges, Part r q := by
  have size : E.execSize = 121 := ite_eq_left tap
  have inside := exec.inside
  have apart := exec.apart
  have vec := exec.vec
  have err := exec.err tap
  rw [size] at inside apart vec err
  have slot180 : Part (E.sp + 180#64, 4) E.range := E.slot _ _ (by decide)
  have inRange : E.range ∈ E.ranges := List.mem_cons_self
  simp only [callRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨helperPart.trans fixed.frame.inside, fixed.apart.mono helperPart, ?_, ?_,
      ⟨_, inRange, helperPart⟩⟩
    · rw [helperRange]
      exact List.forall_mem_singleton.mp (spots_apart (os := [(18446744073709485856#64, 65720)])
        (by decide))
    · rw [helperRange]
      exact SlotsApart.spots (r := (18446744073709485856#64, 65720)) (s := (180#64, 4)) (by decide)
  · refine ⟨fixed.frame.slot _ _ (by rcases place with rfl | rfl <;> decide),
      fixed.apart.mono (E.slot _ _ (by rcases place with rfl | rfl <;> decide)),
      List.forall_mem_singleton.mp (spots_apart (os := [(o, 1)])
        (by rcases place with rfl | rfl <;> decide)),
      SlotsApart.spots (r := (o, 1)) (s := (180#64, 4)) (by rcases place with rfl | rfl <;> decide),
      ⟨_, inRange, E.slot _ _ (by rcases place with rfl | rfl <;> decide)⟩⟩
  · refine ⟨inside, vec, fun z mem => (apart.mono (E.slots stageSlots_fit z mem)).symm,
      (apart.mono slot180).symm, ⟨(E.exec, E.execSize), ?_, by rw [size]; exact .refl⟩⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ exec.listed))
  · refine ⟨fixed.frame.slot _ _ (by decide), fixed.apart.mono (E.slot _ _ (by decide)),
      List.forall_mem_singleton.mp (spots_apart (os := [(18446744073709551592#64, 8)])
        (by decide)),
      SlotsApart.spots (r := (18446744073709551592#64, 8)) (s := (180#64, 4)) (by decide),
      ⟨_, inRange, E.slot _ _ (by decide)⟩⟩
  · refine ⟨fixed.frame.slot _ _ (by decide), fixed.apart.mono (E.slot _ _ (by decide)),
      List.forall_mem_singleton.mp (spots_apart (os := [(18446744073709551584#64, 8)])
        (by decide)),
      SlotsApart.spots (r := (18446744073709551584#64, 8)) (s := (180#64, 4)) (by decide),
      ⟨_, inRange, E.slot _ _ (by decide)⟩⟩
  · exact ⟨fixed.errInside, fixed.errVec.symm,
      fun z mem => (fixed.errApart.mono (E.slots stageSlots_fit z mem)).symm,
      (fixed.errApart.mono slot180).symm, ⟨_, by simp [EvalCall.ranges], .refl⟩⟩

/-- The stores of the check keep the state. -/
theorem Stage.tapChanges (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E) (tap : E.version = 3#64)
    (place : OutSlot o) (keep : H.Quiet (callRanges E o) m heap) :
    Stage H S base start E mine k heap n old room last out cap rows temp := by
  have facts {r : Word × Nat} (mem : r ∈ callRanges E o) := call_facts fixed exec tap place mem
  refine h.next fixed keep.keeps
    (fun _ mem => (facts mem).2.2.1) (fun _ mem => (facts mem).2.1)
    (fun _ mem => (h.away (facts mem).1).1)
    (fun _ mem b mem' => (h.away (facts mem).1).2 b (mem_stageBlocks mem')) (fun r mem => ?_)
    (h.work.quiet keep fun r mem => (facts mem).1)
  obtain ⟨q, own, part⟩ := (facts mem).2.2.2.2
  exact ⟨q, List.mem_append_left _ own, part⟩

/-- They keep the opcode in the frame. -/
theorem tap_opcode (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (tap : E.version = 3#64) (place : OutSlot o) (work : HeapWork H S base m mine k)
    (keep : H.Quiet (callRanges E o) m heap) :
    readLE heap (E.sp + 180#64) 4 = readLE m (E.sp + 180#64) 4 :=
  keep.keeps.read (work.owned (r := (E.sp + 180#64, 4)) ⟨S, List.mem_cons_self,
    (E.slot _ _ (by decide)).trans fixed.frame.inside⟩)
    (Clear.apart (r := (E.sp + 180#64, 4)) fun _ mem =>
    (call_facts fixed exec tap place mem).2.2.2.1)

/-- They keep each slot of the frame apart from the stack of the helper, the
answer byte and the two stack arguments. -/
theorem tap_slot (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (tap : E.version = 3#64) (work : HeapWork H S base m mine k)
    (keep : H.Quiet (callRanges E o) m heap) {q : Word} {n : Nat}
    (fit : (q + 65760#64).toNat + n ≤ 67616)
    (gaps : ∀ z ∈ [(18446744073709485856#64, 65720), (o, 1), (18446744073709551592#64, 8),
      (18446744073709551584#64, 8)], SlotsApart z (q, n)) :
    readLE heap (E.sp + q) n = readLE m (E.sp + q) n := by
  have size : E.execSize = 121 := ite_eq_left tap
  have apart := exec.apart
  rw [size] at apart
  refine keep.keeps.read (work.owned (r := (E.sp + q, n)) ⟨S, List.mem_cons_self,
    (E.slot q n fit).trans fixed.frame.inside⟩) (Clear.apart (r := (E.sp + q, n)) fun r mem => ?_)
  simp only [callRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [helperRange]
    exact (gaps _ List.mem_cons_self).spots
  · exact (gaps _ (List.mem_cons_of_mem _ List.mem_cons_self)).spots
  · exact (apart.mono (E.slot q n fit)).symm
  · exact (gaps _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).spots
  · exact (gaps _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))).spots
  · exact (fixed.errApart.mono (E.slot q n fit)).symm

/-- A change inside one of the places before the tail call. -/
private theorem into {rs : List (Word × Nat)} (E : EvalCall) (o : Word) (h : Changes rs m heap)
    (sub : ∀ r ∈ rs, r ∈ tailRanges E o) : Changes (tailRanges E o) m heap :=
  h.parts fun r mem => ⟨r, sub r mem, .refl⟩

/-- The stores of the helper before its answer. -/
theorem charged_tail (r : Nat → Word) (fs : Word) (sig : List UInt8) (weight : Int) :
    Changes (tailRanges E o) m
      (TapCheckSig.charged m (helperSp E) fs (E.sp + o) E.exec r sig weight) := by
  have entered := into E o (CheckSig.entered_changes m (helperSp E) fs r) (by simp [tailRanges])
  unfold TapCheckSig.charged
  split
  · exact entered.trans (into E o storeLE_changes (by simp [tailRanges]))
  · exact (entered.trans (into E o storeLE_changes (by simp [tailRanges]))).trans
      (into E o storeLE_changes (by simp [tailRanges]))

/-- The budget less 50 as a word. -/
private theorem ofInt_less (w : Int) : BitVec.ofInt 64 (w - 50) = BitVec.ofInt 64 w - 50#64 := by
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_sub, BitVec.toInt_ofInt]

/-- The stack of the helper and the result byte are apart from the budget. -/
private theorem budget_apart (exec : EvalExec S E) (tap : E.version = 3#64) (place : OutSlot o) :
    Apart (stackRange (helperSp E)) (E.exec + 80#64, 8) ∧
      Apart (E.sp + o, 1) (E.exec + 80#64, 8) := by
  have out := (execPart exec tap 80#64 8 (by decide)).2
  exact ⟨out.mono helperPart, out.mono (E.slot o 1 (by rcases place with rfl | rfl <;> decide))⟩

/-- The helper leaves the budget of the reference. -/
theorem charged_budget (exec : EvalExec S E) (tap : E.version = 3#64) (place : OutSlot o)
    {weight : Int} (r : Nat → Word) (fs : Word) (sig : List UInt8)
    (budget : readLE m (E.exec + 80#64) 8 = BitVec.ofInt 64 weight) :
    readLE (TapCheckSig.charged m (helperSp E) fs (E.sp + o) E.exec r sig weight)
      (E.exec + 80#64) 8 = BitVec.ofInt 64 (TapCheckSig.budgetAfter sig weight) := by
  obtain ⟨stack, out⟩ := budget_apart exec tap place
  unfold TapCheckSig.charged TapCheckSig.budgetAfter
  split
  · rw [storeLE_changes.read (Clear.single out.reads),
      (CheckSig.entered_changes m (helperSp E) fs r).read (Clear.single stack.reads), budget]
  · rw [Scan.read_eight, ofInt_less]

/-- It leaves the result byte. -/
theorem charged_byte (exec : EvalExec S E) (tap : E.version = 3#64) (place : OutSlot o)
    {weight : Int} (r : Nat → Word) (fs : Word) (sig : List UInt8) :
    readLE (TapCheckSig.charged m (helperSp E) fs (E.sp + o) E.exec r sig weight)
      (E.sp + o) 1 = if sig = [] then 0#64 else 1#64 := by
  have out := (budget_apart exec tap place).2
  unfold TapCheckSig.charged
  split
  · simp [readLE, storeLE]
  · rw [storeLE_changes.read (Clear.single out.symm.reads)]
    simp [readLE, storeLE]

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
    (eq : TapCheckSig.answer sig key weight = .error e) : e = 48 ∨ e = 28 := by
  unfold TapCheckSig.answer at eq
  split at eq
  · cases eq; exact .inl rfl
  · split at eq
    · cases eq; exact .inr rfl
    · cases eq

/-- The stack of the Schnorr check lies in the stack of the helper. -/
private theorem owned_part :
    Part (schnorrSp E + CheckSchnorr.owned.1, CheckSchnorr.owned.2) (stackRange (helperSp E)) := by
  rw [helperRange]
  have := Part.at_ (s := (E.sp + 18446744073709485856#64, 65720)) 16184#64 49536
    (by decide : (16184#64).toNat + 49536 ≤ 65720)
  rwa [BitVec.add_assoc, show 18446744073709485856#64 + 16184#64 = 18446744073709502040#64 by
    decide, show E.sp + 18446744073709502040#64 = schnorrSp E + CheckSchnorr.owned.1 by
    rw [schnorrSp, BitVec.add_assoc]; rfl] at this

/-- The places that the Schnorr check writes. -/
private theorem schnorr_cases {verdict : Except Script.SpendError Unit} {r : Word × Nat}
    {idle : List (Word × Nat)}
    (mem : r ∈ SchnorrVerdict.report E.err verdict ++ (outputCache E.exec ++ idle) ++
      [(schnorrSp E + CheckSchnorr.owned.1, CheckSchnorr.owned.2)]) :
    r = (E.err, 4) ∨ r = (E.exec + 88#64, 32) ∨ r = (E.exec + 120#64, 1) ∨
      r = (schnorrSp E + CheckSchnorr.owned.1, CheckSchnorr.owned.2) ∨ r ∈ idle := by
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
theorem Stage.tapCheck {g : Nat → Word} {table tx cache : Word} {ctx : CheckContext} {c : Context}
    {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {P : SchnorrPlaces}
    {input : TxIn} {output : TxOut} {annex : Option (List UInt8)} {leaf : Hash256}
    {s : ExecState} {u : State} {post : State → Prop}
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (exec : EvalExec S E) (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode)
    (held : ExecHeld start u.mem E.exec E.single s)
    (weight : 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 63)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (hi : i < rows.length) (hj : j < rows.length) (si : rows[i] = second) (sj : rows[j] = row)
    (place : OutSlot o) (user : back.toNat < 2 ^ 47)
    (call : Calling (E.sp - 32#64) fs g heap coreAMD64EvalCheckSigBase back u)
    (df : u.directionFlag = false) (r7 : u.regs 7 = out + word (24 * i))
    (r6 : u.regs 6 = out + word (24 * j)) (r8 : u.regs 8 = E.exec)
    (r9 : u.regs 9 = (E.flags.truncate 32).zeroExtend 64)
    (checker : readLE u.mem (E.sp - 32#64) 8 = E.checker)
    (versionAt : readLE u.mem (E.sp - 24#64) 4 = (E.version.truncate 32).zeroExtend 64)
    (errAt : readLE u.mem (E.sp - 16#64) 8 = E.err)
    (outAt : readLE u.mem (E.sp - 8#64) 8 = E.sp + o)
    (next : ∀ v returned, CallSite (E.sp - 32#64) fs g back v →
      (v.regs 0).truncate 8 = (if returned then 1#8 else 0#8) →
      H.Quiet (callRanges E o) u.mem v.mem →
      (∀ e, checkSignature c s second.bytes row.bytes = .error e →
        returned = false ∧ readLE v.mem E.err 4 = word (Spend.statusCode e).toNat) →
      (∀ bit s', checkSignature c s second.bytes row.bytes = .ok (bit, s') →
        returned = true ∧ readLE v.mem (E.sp + o) 1 = (if bit then 1#64 else 0#64) ∧
        s' = { s with
          validationWeight := TapCheckSig.budgetAfter second.bytes s.validationWeight }) →
      ExecHeld start v.mem E.exec E.single
        { s with validationWeight := TapCheckSig.budgetAfter second.bytes s.validationWeight } →
      Stage H S base start E mine k v.mem n old room last out cap rows [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := around.fixed
  have tap3 : E.version = 3#64 := by rw [around.versionArg, tap]; rfl
  have req := tapRequest fixed exec tap3 around.flagsArg objects held weight h hi hj si sj place
    user call df r7 r6 r8 r9 checker versionAt errAt outAt
  obtain ⟨-, t, path, outcome⟩ := TapCheckSig.run req
  refine .code path ?_
  have dfT := path.direction.trans df
  have at184 : helperSp E + 184#64 = E.sp - 32#64 - 8 := by unfold helperSp; bv_omega
  have at192 : helperSp E + 192#64 = E.sp - 32#64 := by unfold helperSp; bv_omega
  have link : readLE u.mem (helperSp E + 184#64) 8 = back := by
    have := call.link
    rwa [call.top, ← at184] at this
  have tls := call.tls
  have kept := call.kept
  have widen {rs : List (Word × Nat)} (sub : ∀ r ∈ rs, ∃ q ∈ callRanges E o, Part r q)
      {a b : Memory} (keep : Changes rs a b) : Changes (callRanges E o) a b := keep.parts sub
  have fromTail : ∀ r ∈ tailRanges E o, ∃ q ∈ callRanges E o, Part r q := fun r mem => tail_call mem
  have ours : ∀ r ∈ callRanges E o, H.Owned u.mem r.1 r.2 := fun r mem =>
    h.work.owned ⟨S, List.mem_cons_self, (call_facts fixed exec tap3 place mem).1⟩
  unfold TapCheckSig.Outcome at outcome
  by_cases tails : TapCheckSig.Tails second.bytes row.bytes s.validationWeight
  · rw [ite_eq_left tails] at outcome
    obtain ⟨full, big, size⟩ := tails
    have charged := charged_tail (E := E) (o := o) (m := u.mem) u.regs u.fsBase second.bytes
      s.validationWeight
    have budget := charged_budget (m := u.mem) exec tap3 place u.regs u.fsBase second.bytes
      held.budget
    have after : TapCheckSig.budgetAfter second.bytes s.validationWeight =
        s.validationWeight - 50 := ite_eq_right full
    have slot192 : helperSp E + 192#64 = E.sp + 18446744073709551584#64 := by
      unfold helperSp; bv_omega
    have slot200 : helperSp E + 200#64 = E.sp + 18446744073709551592#64 := by
      unfold helperSp; bv_omega
    have slots : Apart (E.sp + 18446744073709551584#64, 8) (E.sp + 18446744073709551592#64, 8) :=
      SlotsApart.spots (r := (18446744073709551584#64, 8)) (s := (18446744073709551592#64, 8))
        (by decide)
    have budgetOut := (execPart exec tap3 80#64 8 (by decide)).2
    have execSlot (o : Word) (fit : (o + 65760#64).toNat + 8 ≤ 67616) :
        Apart (E.sp + o, 8) (E.exec + 80#64, 8) := budgetOut.mono (E.slot o 8 fit)
    obtain ⟨pcT, tlsT, memT, topT, thisT, sigT, lenT, keyT, keyLenT, versionT, keptT⟩ := outcome
    rw [slot200, slot192] at memT
    have keepT : Changes (tailRanges E o) u.mem t.mem := by
      rw [memT]
      exact (charged.trans (into E o storeLE_changes (by simp [tailRanges]))).trans
        (into E o storeLE_changes (by simp [tailRanges]))
    have budgetT : readLE t.mem (E.exec + 80#64) 8 =
        BitVec.ofInt 64 (s.validationWeight - 50) := by
      rw [memT, storeLE_changes.read (Clear.single (execSlot _ (by decide)).reads),
        storeLE_changes.read (Clear.single (execSlot _ (by decide)).reads), ← after]
      exact budget
    have heldT := tailHeld exec tap3 place held keepT budgetT
    have execT : readLE t.mem (E.sp + 18446744073709551584#64) 8 = E.exec := by
      rw [memT, Scan.read_eight]
    have errT : readLE t.mem (E.sp + 18446744073709551592#64) 8 = E.err := by
      rw [memT, storeLE_changes.read (Clear.single slots.reads), Scan.read_eight]
    have r := schnorrRequest (P := P) (leaf := leaf) fixed exec tap3 objects h hi hj si sj place
      user link keepT heldT
      execT errT pcT (topT.trans rfl) (path.direction.trans df) (tlsT.trans tls) thisT sigT lenT
      keyT keyLenT (by rw [versionT]) size
    refine (CheckSchnorr.checkSchnorrSignature around.services.sha objects.curve
      around.services.faithful r).bind fun v reply => ?_
    obtain ⟨site, result, stored, given, memV⟩ := reply
    have op1 := h.operand fixed hi (Part.refl (r := S))
    rw [si] at op1
    have op2 := h.operand fixed hj (Part.refl (r := S))
    rw [sj] at op2
    have lenNat : (word second.bytes.length).toNat = second.bytes.length := by
      have := h.short second (si ▸ List.getElem_mem hi)
      simp only [word, BitVec.toNat_ofNat]
      omega
    have clear {a : Word} {i : Nat} (away : Apart S (a, i)) : Clear (tailRanges E o) a i :=
      Clear.apart (r := (a, i)) fun q mem =>
        away.mono (tailRanges_part fixed exec tap3 place mem)
    have sigData : argument t.mem second.ptr (word second.bytes.length) = second.bytes := by
      rw [keepT.argument (by rw [lenNat]; exact clear op1.awayData)]
      exact op1.data
    have keyData : argument t.mem row.ptr 32#64 = row.bytes := by
      have := op2.data
      rw [size] at this
      have k32 : (32#64).toNat = row.bytes.length := by rw [size]; rfl
      rw [keepT.argument (by rw [k32]; exact clear op2.awayData)]
      exact this
    change (v.regs 0).truncate 8 = if (ctx.checkSchnorrSignature annex
      (some (tapExtension leaf { s with validationWeight := s.validationWeight - 50 }))
      (argument t.mem second.ptr (word second.bytes.length)) (argument t.mem row.ptr 32#64)).isOk
      then 1#8 else 0#8 at result
    dsimp only [tapPlaces, SchnorrPlaces.spare] at stored memV given
    rw [sigData, keyData] at result stored memV
    have ref := TapCheckSig.tails_answer (s := s) (sc := ctx.spendChecker) (annex := annex)
      (leaf := leaf) tap objects.checker ⟨full, big, size⟩
    rw [Script.CheckContext.spendChecker_checkSchnorr] at ref
    have extEq : tapExtension leaf { s with validationWeight := s.validationWeight - 50 } =
        { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition s } := rfl
    rw [extEq] at result stored memV
    generalize ctx.checkSchnorrSignature annex
      (some { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition s })
      second.bytes row.bytes = verdict at result stored memV ref
    have size121 : E.execSize = 121 := ite_eq_left tap3
    have execOut := exec.apart
    have execErr := exec.err tap3
    rw [size121] at execOut execErr
    have ownedOut : Apart (schnorrSp E + CheckSchnorr.owned.1, CheckSchnorr.owned.2)
        (E.exec, 121) := execOut.mono (owned_part.trans helperPart)
    have cacheIn (o : Word) (i : Nat) (fit : o.toNat + i ≤ 121) :
        Part (E.exec + o, i) (E.exec, 121) := Part.at_ (s := (E.exec, 121)) o i fit
    have hidden := objects.spend.kind.hidden
    have hT := h.tapChanges fixed exec tap3 place (.changes (widen fromTail keepT) ours)
    have execOwn : H.Owned t.mem E.exec 121 :=
      hT.work.owned (r := (E.exec, 121)) ⟨S, List.mem_cons_self, size121 ▸ exec.inside⟩
    have schnorrSub : ∀ r ∈ SchnorrVerdict.report E.err verdict ++
        (outputCache E.exec ++ P.idle) ++
        [(schnorrSp E + CheckSchnorr.owned.1, CheckSchnorr.owned.2)],
        ∃ q ∈ callRanges E o ++ P.idle, Part r q := by
      intro r mem
      rcases schnorr_cases mem with rfl | rfl | rfl | rfl | own
      · exact ⟨_, by simp [callRanges], .refl⟩
      · exact ⟨(E.exec, 121), by simp [callRanges], cacheIn 88#64 32 (by decide)⟩
      · exact ⟨(E.exec, 121), by simp [callRanges], cacheIn 120#64 1 (by decide)⟩
      · exact ⟨_, by simp [callRanges], owned_part⟩
      · exact ⟨r, List.mem_append_right _ own, .refl⟩
    have keepV : H.Quiet (callRanges E o) u.mem v.mem :=
      hidden.quiet (((widen fromTail keepT).mono fun _ => List.mem_append_left _).trans
        (memV.parts schnorrSub)) ours
    have readV (o : Word) (i : Nat) (fit : o.toNat + i ≤ 121)
        (one : SlotsApart (88#64, 32) (o, i)) (two : SlotsApart (120#64, 1) (o, i)) :
        readLE v.mem (E.exec + o) i = readLE t.mem (E.exec + o) i := by
      refine memV.read (Clear.apart (r := (E.exec + o, i)) fun q mem => ?_)
      rcases schnorr_cases mem with rfl | rfl | rfl | rfl | own
      · exact execErr.symm.mono_right (cacheIn o i fit)
      · exact one.spots
      · exact two.spots
      · exact ownedOut.mono_right (cacheIn o i fit)
      · exact (hidden.apart (r := (E.exec, 121)) execOwn own).mono_right (cacheIn o i fit)
    have siteV : CallSite (E.sp - 32#64) fs g back v := by
      refine ⟨site.pc.trans ?_, site.top.trans ?_, fun j mem =>
        (site.kept j mem).trans ((keptT j mem).trans (kept j mem)), site.tls.trans
        (tlsT.trans tls), site.direction⟩
      · rw [topT]
        exact (tail_link fixed exec tap3 place keepT).trans link
      · rw [topT, BitVec.add_assoc]
        exact at192
    refine next v verdict.isOk siteV result keepV (fun e eq => ?_) (fun bit s' eq => ?_)
      ?_ (h.tapChanges fixed exec tap3 place keepV)
    · rw [ref] at eq
      cases verdict with
      | ok _ => cases eq
      | error e0 =>
        cases eq
        exact ⟨rfl, (stored e0 rfl fixed.errSome).trans (TapCheckSig.number_status e0)⟩
    · rw [ref] at eq
      cases verdict with
      | error _ => cases eq
      | ok _ =>
        cases eq
        refine ⟨rfl, ?_, by rw [after]⟩
        have outSlot : Apart (E.sp + o, 1) (E.sp + 18446744073709551584#64, 8) ∧
            Apart (E.sp + o, 1) (E.sp + 18446744073709551592#64, 8) :=
          ⟨SlotsApart.spots (r := (o, 1)) (s := (18446744073709551584#64, 8))
              (by rcases place with rfl | rfl <;> decide),
            SlotsApart.spots (r := (o, 1)) (s := (18446744073709551592#64, 8))
              (by rcases place with rfl | rfl <;> decide)⟩
        have outRange : Part (E.sp + o, 1) E.range :=
          E.slot o 1 (by rcases place with rfl | rfl <;> decide)
        have outOwn : H.Owned t.mem (E.sp + o) 1 := hT.work.owned (r := (E.sp + o, 1))
          ⟨S, List.mem_cons_self, outRange.trans fixed.frame.inside⟩
        have outClear : Clear (SchnorrVerdict.report E.err (.ok ()) ++
            (outputCache E.exec ++ P.idle) ++
            [(schnorrSp E + CheckSchnorr.owned.1, CheckSchnorr.owned.2)]) (E.sp + o) 1 := by
          refine Clear.apart (r := (E.sp + o, 1)) fun q mem => ?_
          rcases schnorr_cases mem with rfl | rfl | rfl | rfl | own
          · exact (fixed.errApart.mono outRange).symm
          · exact (execOut.mono outRange).symm.mono (cacheIn 88#64 32 (by decide))
          · exact (execOut.mono outRange).symm.mono (cacheIn 120#64 1 (by decide))
          · have gap : Apart (E.sp + o, 1) (stackRange (helperSp E)) := by
              rw [helperRange]
              exact SlotsApart.spots (r := (o, 1)) (s := (18446744073709485856#64, 65720))
                (by rcases place with rfl | rfl <;> decide)
            exact (gap.mono_right owned_part).symm
          · exact hidden.apart (r := (E.sp + o, 1)) outOwn own
        rw [memV.read outClear, memT, storeLE_changes.read (Clear.single outSlot.1.symm.reads),
          storeLE_changes.read (Clear.single outSlot.2.symm.reads), charged_byte exec tap3 place,
          ite_eq_right full]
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
        · exact .inl ownedOut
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
    have refAns {nn : Word} := TapCheckSig.answer_error (c := c) (s := s) (sig := second.bytes)
      (key := row.bytes) (n := nn) tap tails
    have refOk {b : Bool} := TapCheckSig.answer_ok (c := c) (s := s) (sig := second.bytes)
      (key := row.bytes) (bit := b) tap tails
    have charged := charged_tail (E := E) (o := o) (m := u.mem) u.regs u.fsBase second.bytes
      s.validationWeight
    have budget := charged_budget (m := u.mem) exec tap3 place u.regs u.fsBase second.bytes
      held.budget
    have siteOf (v : Word) (M : Memory) (backT : TapCheckSig.Back u.mem (helperSp E) u.fsBase
        u.regs v M t) : CallSite (E.sp - 32#64) fs g back t := by
      obtain ⟨pcT, tlsT, -, topT, -, keptT⟩ := backT
      exact ⟨pcT.trans link, topT.trans at192, fun j mem => (keptT j mem).trans (kept j mem),
        tlsT.trans tls, dfT⟩
    cases ans : TapCheckSig.answer second.bytes row.bytes s.validationWeight with
    | error e =>
      rw [ans] at outcome
      have site := siteOf _ _ outcome
      obtain ⟨-, -, memT, -, r0T, -⟩ := outcome
      obtain ⟨e', eq', code⟩ := refAns ans
      have keepT : Changes (tailRanges E o) u.mem t.mem := by
        rw [memT]
        exact charged.trans (into E o storeLE_changes (by simp [tailRanges]))
      have budgetT : readLE t.mem (E.exec + 80#64) 8 =
          BitVec.ofInt 64 (TapCheckSig.budgetAfter second.bytes s.validationWeight) := by
        have err := exec.err tap3
        have size : E.execSize = 121 := ite_eq_left tap3
        rw [size] at err
        rw [memT, storeLE_changes.read (Clear.single (err.symm.mono_right
          (Part.at_ (s := (E.exec, 121)) 80#64 8 (by decide : (80#64).toNat + 8 ≤ 121))).reads)]
        exact budget
      have all := widen fromTail keepT
      refine next t false site (by rw [r0T]; rfl) (.changes all ours) (fun e0 eq => ⟨rfl, ?_⟩)
        (fun bit s' eq => by rw [eq'] at eq; cases eq)
        (tailHeld exec tap3 place held keepT budgetT)
        (h.tapChanges fixed exec tap3 place (.changes all ours))
      rw [eq'] at eq
      cases eq
      rw [memT, read_four, code]
      rcases answer_small ans with rfl | rfl <;> decide
    | ok b =>
      rw [ans] at outcome
      have site := siteOf _ _ outcome
      obtain ⟨-, -, memT, -, r0T, -⟩ := outcome
      have ref := refOk ans
      have keepT : Changes (tailRanges E o) u.mem t.mem := by rw [memT]; exact charged
      have all := widen fromTail keepT
      have bit : b = decide (second.bytes ≠ []) := by
        unfold TapCheckSig.answer at ans
        split at ans
        · cases ans
        · split at ans
          · cases ans
          · cases ans; rfl
      refine next t true site (by rw [r0T]; rfl) (.changes all ours)
        (fun e0 eq => by rw [ref] at eq; cases eq)
        (fun bit' s' eq => ?_) (tailHeld exec tap3 place held keepT (memT ▸ budget))
        (h.tapChanges fixed exec tap3 place (.changes all ours))
      rw [ref] at eq
      cases eq
      refine ⟨rfl, ?_, rfl⟩
      rw [memT, charged_byte exec tap3 place, bit]
      by_cases none : second.bytes = [] <;> simp [none]

end BtcLean.Impl.ISA.X86.Interpreter
