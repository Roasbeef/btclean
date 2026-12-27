import BtcLean.Impl.ISA.RV64.OpTapscriptAnswer
import BtcLean.Impl.ISA.Spend.TapscriptRule

/-!
  # btcd's CHECKSIG opcode in tapscript on RV64

  This module joins the whole tapscript case of opcodeCheckSig, from the end of
  the two pops to the point where the opcode knows its answer. The signature,
  the key, the transaction, the engine and all addresses are arbitrary.

  The instructions of the Go runtime, of the BIP340 package and of the double
  hash stay outside the proof. Contracts take their place.

  Checked claims:
  * The opcode gives the answer of the BIP342 rule for one signature check:
    true, false, or a script error.
  * A signature that is not empty lowers the budget of the input by 50. Apart
    from this only the frame of the opcode and free heap memory change.
  * After an answer the next check finds the remaining budget.
-/

namespace BtcLean.Impl.ISA.RV64.OpTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Spend (tapscriptCheck)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link x sc : Word}
  {depth e fee most : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {q : Operands} {sig key : List UInt8} {ctx : SpendContext} {w : BitVec 32}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension}

/-- The rules for the key and the signature check, after the charge. -/
private theorem keyRun (tools : CallTools p lib H (depth - 480) I start e fee most)
    (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (checkSig + 512) (held q link sig key) 0 s)
    (loaded : Loaded q sig s.regs)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I start q.vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H e most fee I start sc)
    (even : link &&& ~~~1 = link) (deep : 8 ≤ e ∧ e + 568 ≤ depth)
    (room : signCost H fee ext annex sig ≤ H.room first) (enough : sig = [] ∨ 50 ≤ w.toInt) :
    Served p lib (Answered p H sp g depth I start first q link sig
      (tapscriptCheck w.toInt (discourages start q.vm) (accepts ctx annex key sig (some ext)) sig
        key) (signCost H fee ext annex sig)) s := by
  have small : 0 + H.charge 24 ≤ signCost H fee ext annex sig := error_signCost
  unfold tapscriptCheck
  rw [ite_eq_right fun no => absurd (enough.resolve_left no.1) (by omega)]
  refine RV64.Served.block (rules code h loaded check.flags
    check.engine.2.2.2.1 (lt_of_le_of_lt keys.room.1 q.keyCap.isLt)) fun t ⟨ht, loaded, five⟩ => ?_
  unfold ruled at ht
  by_cases nil : key = []
  · rw [ite_eq_left nil] at ht ⊢
    refine RV64.Served.block (raise code (k := (622, 654)) (by simp) ht) fun u hu => ?_
    exact (failRun tools hu (by decide) (of_decide_eq_true rfl) (by simp)
      (fun t ht => leaveKey code (k := 654) (by simp) ht even) (by omega) (by omega)).mono
        fun _ done => done.weaken small
  rw [ite_eq_right nil] at ht ⊢
  by_cases unknown : key.length ≠ 32 ∧ discourages start q.vm
  · rw [ite_eq_left unknown] at ht ⊢
    refine RV64.Served.block (raise code (k := (544, 588)) (by simp) ht) fun u hu => ?_
    exact (failRun tools hu (by decide) (of_decide_eq_true rfl) (by simp)
      (fun t ht => leaveKey code (k := 588) (by simp) ht even) (by omega) (by omega)).mono
        fun _ done => done.weaken small
  rw [ite_eq_right unknown] at ht ⊢
  refine RV64.Served.block (choose code ht loaded five
    (lt_of_le_of_lt sigs.room.1 q.sigCap.isLt)) fun u ⟨hu, loaded, five⟩ => ?_
  by_cases empty : sig = []
  · rw [ite_eq_left empty] at hu ⊢
    exact .done ⟨loaded.2.2.2, (hu.forget (l' := kept q link sig) (by simp)).weaken
      (Nat.zero_le _)⟩
  rw [ite_eq_right empty] at hu ⊢
  rw [signCost, ite_eq_right empty] at room ⊢
  simpa using checkRun tools code hu loaded five keys sigs full check cache empty even deep
    (by omega)

/-- Every run from the end of the pops reaches the answer of the BIP342 rule. The
budget `w` is the validation weight that is left for the input. -/
theorem tapscriptRun
    (h : InOp p H sp g depth I s.mem s.mem (checkSig + 108) (held q link sig key) 0 s)
    (loaded : Loaded q sig s.regs) (tools : CallTools p lib H (depth - 480) I s.mem e fee most)
    (code : Linked p I s.mem opText)
    (keys : SliceReg (fun x => p.readable x ∧ I x) s.mem q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) s.mem q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I s.mem q.vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H e most fee I s.mem sc)
    (budget : Budget p H ⟨sp, depth, 1104⟩ I s.mem x w) (line : x.toNat % 8 = 0)
    (even : link &&& ~~~1 = link) (deep : 8 ≤ e ∧ e + 568 ≤ depth)
    (room : signCost H fee ext annex sig ≤ H.room s.mem) :
    Served p lib (fun t =>
      Answered p H sp g depth I s.mem (charged s.mem x w sig) q link sig
        (tapscriptCheck w.toInt (discourages s.mem q.vm) (accepts ctx annex key sig (some ext)) sig
          key) (signCost H fee ext annex sig) t ∧
      (sig = [] ∨ 50 ≤ w.toInt →
        Budget p H ⟨sp, depth, 1104⟩ I t.mem x (remaining w sig))) s := by
  have aligned := check.engine.2.2.2.1
  have short : sig.length < 2 ^ 64 := lt_of_le_of_lt sigs.room.1 q.sigCap.isLt
  refine Served.mono (post := Answered p H sp g depth I s.mem (charged s.mem x w sig) q link sig
    (tapscriptCheck w.toInt (discourages s.mem q.vm) (accepts ctx annex key sig (some ext)) sig key)
    (signCost H fee ext annex sig)) ?_ fun t done => ⟨done, fun enough =>
      (budget.charged enough).now done.locals
        (by change ∀ r ∈ opArea, r.1 + r.2 ≤ 1104; decide)⟩
  refine RV64.Served.block (select code h loaded check.select aligned)
    fun t ⟨ht, loaded, t5, t6⟩ => ?_
  refine (fourRounds (R := Clearing p H sp g depth I s.mem s.mem q link sig key 0)
    (fun t n small h => clear code small h) ⟨ht, loaded, t5, t6⟩).bind fun u hu => ?_
  refine RV64.Served.block (route code hu check.select aligned short) fun v ⟨hv, loaded, v5⟩ => ?_
  unfold charged
  by_cases empty : sig = []
  · rw [ite_eq_left empty] at hv ⊢
    exact keyRun tools code hv loaded keys sigs full check cache even deep room (.inl empty)
  rw [ite_eq_right empty] at hv ⊢
  have left : H.room (tallied s.mem x (w - 50)) = H.room s.mem :=
    (H.view s.mem _ (budget.spare s.mem (w - 50))).2
  refine RV64.Served.block (tally code hv loaded v5 line budget) fun y ⟨hy, loaded⟩ => ?_
  by_cases small : w.toInt < 50
  · rw [ite_eq_left small] at hy
    unfold tapscriptCheck
    rw [ite_eq_left ⟨empty, small⟩]
    refine RV64.Served.block (raise code (k := (442, 474)) (by simp) hy) fun z hz => ?_
    have price : 0 + H.charge 24 ≤ signCost H fee ext annex sig := error_signCost
    exact (failRun tools hz (by decide) (of_decide_eq_true rfl) (by simp)
      (fun t ht => leaveBudget code ht even) (by omega) (by omega)).mono
        fun _ done => done.weaken price
  rw [ite_eq_right small] at hy
  exact keyRun tools code hy loaded keys sigs full check cache even deep (by omega)
    (.inr (by omega))

end BtcLean.Impl.ISA.RV64.OpTapscript
