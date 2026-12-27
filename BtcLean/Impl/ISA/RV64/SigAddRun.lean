import BtcLean.Impl.ISA.RV64.SigAddVerdict
import BtcLean.Impl.ISA.RV64.TapscriptCalls
import BtcLean.Impl.ISA.Spend.TapscriptRule

/-!
  # btcd's CHECKSIGADD opcode on RV64

  This module joins the blocks of opcodeCheckSigAdd with its callees, from the
  end of the last pop to the call of PushInt or to the return of an error. The
  signature, the number, the key, the transaction, the engine and all addresses
  are arbitrary.

  The instructions of the Go runtime, of the BIP340 package and of the double
  hash stay outside the proof. Contracts take their place.

  Checked claims:
  * The opcode uses the same BIP342 rule for one signature check as OP_CHECKSIG.
    It pushes the number for an empty signature and the next number for a valid
    one, and it returns an error in every other case.
  * A signature that is not empty lowers the budget of the input by 50. Apart
    from this only the frame of the opcode and free heap memory change.
  * After an answer the next check finds the remaining budget.
-/

namespace BtcLean.Impl.ISA.RV64.SigAdd

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend (tapscriptCheck)
open BtcLean.Impl.ISA.RV64.OpTapscript (Operands Loaded)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

/-- What the opcode does with the answer of the rule. Without an answer it returns
an error to its caller. Otherwise it pushes the count. -/
def Answered (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : Operands) (link num : Word) (answer : Option Bool) (cost : Nat)
    (t : State) : Prop :=
  match answer with
  | none => Fails 1016 sp g link t ∧
      GoLocals writerAssert p H ⟨sp, depth, 1064⟩ g I start first addArea (kept q link num) cost
        t.mem
  | some bit => Pushes p H sp g depth I start first q link num cost bit t

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link num x b sc : Word}
  {depth cost e fee most : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {q : Operands} {sig key : List UInt8} {area : List (Nat × Nat)} {ctx : SpendContext}
  {w : BitVec 32} {annex : Option (List UInt8)} {ext : ScriptPathExtension} {l : Fields}

/-- The frame after every answer. -/
theorem Answered.locals {answer : Option Bool}
    (h : Answered p H sp g depth I start first q link num answer cost s) :
    GoLocals writerAssert p H ⟨sp, depth, 1064⟩ g I start first addArea (kept q link num) cost
      s.mem := by
  cases answer with
  | none => exact h.2
  | some bit => exact h.1.locals

/-- A larger cost is also a bound. -/
theorem Answered.weaken {answer : Option Bool} {more : Nat}
    (h : Answered p H sp g depth I start first q link num answer cost s) (le : cost ≤ more) :
    Answered p H sp g depth I start first q link num answer more s := by
  cases answer with
  | none => exact ⟨h.1, h.2.weaken le⟩
  | some bit => exact ⟨h.1.weaken le, h.2⟩

/-- Both copies together move the 36 words of the constructor's result. -/
private theorem copyRun (code : Linked p I start addText)
    (h : ReadyIn 1064 area p H sp g depth I start first (sigAdd + 482) (kept q link num) cost s) :
    Served p lib (fun u =>
      ReadyIn 1064 copies p H sp g depth I start s.mem
        (if s.regs 10 = 0 then sigAdd + 722 else sigAdd + 826) (kept q link num) 0 u ∧
      u.regs 10 = s.regs 10 ∧
      ∀ i < 36, readLE u.mem (sp + word (408 + 8 * i)) 8 =
        readLE s.mem (sp + word (8 + 8 * i)) 8) s := by
  refine RV64.Served.block (copyStart code h) fun t ht => ?_
  refine (fourRounds (fun t n small h => copyFirst code small h) ht).bind fun u hu => ?_
  refine RV64.Served.block (copyNext code hu) fun v ⟨one, hv⟩ => ?_
  refine (fourRounds (fun t n small h => copySecond code small h) hv).bind fun w hw => ?_
  exact RV64.Served.block (copyEnd code hw) fun y ⟨two, hy, y10⟩ =>
    .done ⟨hy, y10, fun i small => (two.done i small).trans (one.done i small)⟩

/-- The opcode converts an error that it built and returns it. -/
private theorem failRun (tools : CallTools p lib H (depth - 480) I start e fee most)
    (h : Raises 1064 addArea p H sp g depth I start first l cost 992 b s) (even : b &&& ~~~1 = b)
    (avoid : Avoid l [(8, 16)] 1064) (sub : ∀ f ∈ kept q link num, f ∈ l)
    (leave : ∀ t, InAdd p H sp g depth I start first b l (cost + H.charge 24) t →
      CheckedArrives p t fun u => Fails 1016 sp g link u ∧ u.mem = t.mem)
    (deep : e ≤ depth) (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib
      (Answered p H sp g depth I start first q link num none (cost + H.charge 24)) s :=
  (failCall tools h even (by decide) avoid (by decide) leave deep room).mono
    fun _ ⟨failed, locals⟩ => ⟨failed, locals.forget sub⟩

/-- After the verify method the opcode pushes the count or fails. -/
private theorem settle (tools : CallTools p lib H (depth - 480) I start e fee most)
    (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (sigAdd + 728) (kept q link num) cost s) {bit : Bool}
    (at_ : s.regs 10 &&& 0xff = if bit then 1 else 0) (even : link &&& ~~~1 = link)
    (deep : e ≤ depth) (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib (Answered p H sp g depth I start first q link num (if bit then some true else none)
      (cost + H.charge 24)) s := by
  cases bit with
  | true =>
    exact RV64.Served.block (accept code h at_) fun t ht =>
      .done ⟨ht.1.weaken (Nat.le_add_right _ _), ht.2⟩
  | false =>
    exact RV64.Served.block (refuse code h at_) fun u hu =>
      failRun tools hu (by decide) (of_decide_eq_true rfl) (fun _ => id)
        (fun t ht => leaveRefusal code ht even) deep room

/-- The opcode checks a signature that is not empty under a key that passed the
length rules. -/
private theorem checkRun (tools : CallTools p lib H (depth - 480) I start e fee most)
    (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (sigAdd + 402) (held q link num sig key) cost s)
    (loaded : Loaded q sig s.regs) (five : s.regs 5 = word key.length)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I start q.vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H e most fee I start sc)
    (even : link &&& ~~~1 = link) (deep : 8 ≤ e ∧ e + 568 ≤ depth)
    (room : cost + checkCost H fee ext annex ≤ H.room first) :
    Served p lib (Answered p H sp g depth I start first q link num
      (if key.length = 32 ∧ ¬accepts ctx annex key sig (some ext) then none else some true)
      (cost + checkCost H fee ext annex)) s := by
  unfold checkCost at room ⊢
  refine RV64.Served.block (prepare code h loaded five) fun t ⟨⟨loaded, five⟩, ht⟩ => ?_
  refine (fourRounds (fun t n small h => wipe code small h) ht).bind fun u hu => ?_
  refine RV64.Served.block (construct code hu loaded five)
    fun u ⟨hu, u1, a0, a1, a2, a3, a4, a5, a6⟩ => ?_
  refine (buildCall tools (hu.forget (l' := kept q link num) (by simp)) u1 (by decide)
    (by rw [a0, a1, a2]; exact keys) (by rw [a3, a4, a5]; exact sigs) a6 (by rw [a0]; exact full)
    check (of_decide_eq_true rfl) (by decide) (by decide) (by omega) (by omega)).bind
    fun v ⟨hv, taken⟩ => ?_
  refine (copyRun code hv).bind fun w ⟨hw, w10, words⟩ => ?_
  have joined := hv.locals.step (os := []) (rs := copies) hw.locals.effect
    (fun _ no => by cases no) (of_decide_eq_true rfl) (by decide)
    (by change ∀ r ∈ copies, r.1 + r.2 ≤ 1064; decide)
  by_cases fine : v.regs 10 = 0
  · rw [ite_eq_left fine] at hw
    refine RV64.Served.block (invoke code hw) fun y ⟨hy, y1, y10, ym⟩ => ?_
    rw [fine] at taken
    rw [← ym] at joined words
    refine (verifyCall (c := 408) (copies := copies) tools
      (⟨hy.pc, hy.stack, hy.thread, joined⟩ :
        InAdd p H sp g depth I start first dispatch (kept q link num) (cost + buildCost H fee + 0)
          y) y1 (by decide) y10 taken cache hv.locals.frame hy.locals.effect words (by decide)
      (by decide) (by decide) check (of_decide_eq_true rfl) (by decide) deep (by omega)).bind
      fun z ⟨hz, bit⟩ => ?_
    have rest {bit : Bool} (at_ : z.regs 10 &&& 0xff = if bit then 1 else 0) :=
      (settle tools code hz at_ even (by omega) (by omega)).mono
        fun _ done => done.weaken (more := cost + (buildCost H fee + scriptCost H fee ext annex +
          H.charge 24)) (by omega)
    by_cases bad : key.length = 32 ∧ ¬accepts ctx annex key sig (some ext)
    · rw [ite_eq_left bad] at bit ⊢
      exact rest (bit := false) bit
    rw [ite_eq_right bad] at bit ⊢
    exact rest (bit := true) bit
  rw [ite_eq_right fine] at hw
  obtain ⟨size, bad⟩ := not_not.mp fun no => fine (taken.fine.mpr no)
  have refused : ¬accepts ctx annex key sig (some ext) := by
    unfold accepts
    rw [bad]
    exact Bool.false_ne_true
  rw [ite_eq_left ⟨size, refused⟩]
  refine RV64.Served.block (giveUp code hw (w10.trans_ne fine) even) fun y ⟨failed, ym⟩ =>
    .done ⟨failed, ?_⟩
  rw [ym]
  exact joined.weaken (by omega)

/-- The rules for the key and the signature check, after the charge. -/
private theorem keyRun (tools : CallTools p lib H (depth - 480) I start e fee most)
    (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (sigAdd + 234) (held q link num sig key) 0 s)
    (loaded : Loaded q sig s.regs)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I start q.vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H e most fee I start sc)
    (even : link &&& ~~~1 = link) (deep : 8 ≤ e ∧ e + 568 ≤ depth)
    (room : signCost H fee ext annex sig ≤ H.room first) (enough : sig = [] ∨ 50 ≤ w.toInt) :
    Served p lib (Answered p H sp g depth I start first q link num
      (tapscriptCheck w.toInt (discourages start q.vm) (accepts ctx annex key sig (some ext)) sig
        key) (signCost H fee ext annex sig)) s := by
  have small : 0 + H.charge 24 ≤ signCost H fee ext annex sig := error_signCost
  unfold tapscriptCheck
  rw [ite_eq_right fun no => absurd (enough.resolve_left no.1) (by omega)]
  refine RV64.Served.block (rules code h loaded check.flags check.engine.2.2.2.1
    (lt_of_le_of_lt keys.room.1 q.keyCap.isLt)) fun t ⟨ht, loaded, five⟩ => ?_
  unfold ruled at ht
  by_cases nil : key = []
  · rw [ite_eq_left nil] at ht ⊢
    refine RV64.Served.block (raise code (k := (342, 372)) (by simp) ht) fun u hu => ?_
    exact (failRun tools hu (by decide) (of_decide_eq_true rfl) (by simp)
      (fun t ht => leave code (k := 372) (by simp) ht even) (by omega) (by omega)).mono
        fun _ done => done.weaken small
  rw [ite_eq_right nil] at ht ⊢
  by_cases unknown : key.length ≠ 32 ∧ discourages start q.vm
  · rw [ite_eq_left unknown] at ht ⊢
    refine RV64.Served.block (raise code (k := (266, 308)) (by simp) ht) fun u hu => ?_
    exact (failRun tools hu (by decide) (of_decide_eq_true rfl) (by simp)
      (fun t ht => leave code (k := 308) (by simp) ht even) (by omega) (by omega)).mono
        fun _ done => done.weaken small
  rw [ite_eq_right unknown] at ht ⊢
  refine RV64.Served.block (choose code ht loaded five
    (lt_of_le_of_lt sigs.room.1 q.sigCap.isLt)) fun u ⟨hu, loaded, five⟩ => ?_
  by_cases empty : sig = []
  · rw [ite_eq_left empty] at hu ⊢
    exact RV64.Served.block (skip code (hu.forget (l' := kept q link num) (by simp)))
      fun v hv => .done ⟨hv.1.weaken (Nat.zero_le _), hv.2⟩
  rw [ite_eq_right empty] at hu ⊢
  rw [signCost, ite_eq_right empty] at room ⊢
  simpa using checkRun tools code hu loaded five keys sigs full check cache even deep (by omega)

/-- Every run from the end of the last pop reaches the push of the count or the
return of an error, as the BIP342 rule says. The budget `w` is the validation
weight that is left for the input. -/
theorem sigAddRun
    (h : InAdd p H sp g depth I s.mem s.mem (sigAdd + 112) (popped q link num key) 0 s)
    (slice : s.regs 10 = q.sig ∧ s.regs 11 = word sig.length ∧ s.regs 12 = q.sigCap)
    (fine : s.regs 13 = 0) (tools : CallTools p lib H (depth - 480) I s.mem e fee most)
    (code : Linked p I s.mem addText)
    (keys : SliceReg (fun x => p.readable x ∧ I x) s.mem q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) s.mem q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I s.mem q.vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H e most fee I s.mem sc)
    (budget : Budget p H ⟨sp, depth, 1064⟩ I s.mem x w) (line : x.toNat % 8 = 0)
    (even : link &&& ~~~1 = link) (deep : 8 ≤ e ∧ e + 568 ≤ depth)
    (room : signCost H fee ext annex sig ≤ H.room s.mem) :
    Served p lib (fun t =>
      Answered p H sp g depth I s.mem (charged s.mem x w sig) q link num
        (tapscriptCheck w.toInt (discourages s.mem q.vm) (accepts ctx annex key sig (some ext)) sig
          key) (signCost H fee ext annex sig) t ∧
      (sig = [] ∨ 50 ≤ w.toInt →
        Budget p H ⟨sp, depth, 1064⟩ I t.mem x (remaining w sig))) s := by
  refine Served.mono (post := Answered p H sp g depth I s.mem (charged s.mem x w sig) q link num
    (tapscriptCheck w.toInt (discourages s.mem q.vm) (accepts ctx annex key sig (some ext)) sig key)
    (signCost H fee ext annex sig)) ?_ fun t done => ⟨done, fun enough =>
      (budget.charged enough).now done.locals
        (by change ∀ r ∈ addArea, r.1 + r.2 ≤ 1064; decide)⟩
  refine RV64.Served.block (save code h slice fine (lt_of_le_of_lt sigs.room.1 q.sigCap.isLt))
    fun v ⟨hv, slice, engine⟩ => ?_
  unfold charged
  by_cases empty : sig = []
  · rw [ite_eq_left empty] at hv ⊢
    exact keyRun tools code hv ⟨slice.1, slice.2.1, slice.2.2, engine empty⟩ keys sigs full check
      cache even deep room (.inl empty)
  rw [ite_eq_right empty] at hv ⊢
  have left : H.room (tallied s.mem x (w - 50)) = H.room s.mem :=
    (H.view s.mem _ (budget.spare s.mem (w - 50))).2
  refine RV64.Served.block (tally code hv slice check.select check.engine.2.2.2.1 line budget)
    fun y ⟨hy, loaded⟩ => ?_
  by_cases small : w.toInt < 50
  · rw [ite_eq_left small] at hy
    unfold tapscriptCheck
    rw [ite_eq_left ⟨empty, small⟩]
    refine RV64.Served.block (raise code (k := (162, 192)) (by simp) hy) fun z hz => ?_
    have price : 0 + H.charge 24 ≤ signCost H fee ext annex sig := error_signCost
    exact (failRun tools hz (by decide) (of_decide_eq_true rfl) (by simp)
      (fun t ht => leave code (k := 192) (by simp) ht even) (by omega) (by omega)).mono
        fun _ done => done.weaken price
  rw [ite_eq_right small] at hy
  exact keyRun tools code hy (loaded (by omega)) keys sigs full check cache even deep (by omega)
    (.inr (by omega))

end BtcLean.Impl.ISA.RV64.SigAdd
