import BtcLean.Impl.ISA.Spend.TapscriptRule
import BtcLean.Impl.ISA.X86.OpTapscriptAnswer

/-!
  # btcd's CHECKSIG opcode in tapscript on x86-64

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

namespace BtcLean.Impl.ISA.X86.OpTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (tapscriptCheck)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (popped Entry)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link x sc : Word}
  {depth cost e fee most : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {q : SigParse.Args} {sig key : List UInt8} {ctx : SpendContext} {w : BitVec 32}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension}

/-- The rules for the key and the signature check, after the charge. -/
private theorem keyRun (tools : CallTools p lib H (depth - 496) I start e fee most)
    (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 692) sp g) (held q link sig key) 0 s)
    (loaded : Loaded q sig s.regs)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I start q.vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I start sc)
    (canonical : link.toNat < 2 ^ 47) (deep : 16 ≤ e ∧ e + 608 ≤ depth)
    (room : signCost H fee ext annex sig ≤ H.room first) (enough : sig = [] ∨ 50 ≤ w.toInt) :
    Served p lib (Answered p H sp g depth I start first q link sig
      (tapscriptCheck w.toInt (discourages start q.vm) (accepts ctx annex key sig (some ext)) sig
        key) (signCost H fee ext annex sig)) s := by
  have user := tools.build.parse.user
  have small : 0 + H.charge 24 ≤ signCost H fee ext annex sig := error_signCost
  unfold tapscriptCheck
  rw [ite_eq_right fun no => absurd (enough.resolve_left no.1) (by omega)]
  refine Served.block (rules user code h loaded check.flags
    (lt_of_le_of_lt keys.room.1 q.keyCap.isLt)) fun t ⟨ht, facts⟩ => ?_
  unfold ruled at ht
  by_cases nil : key = []
  · rw [ite_eq_left nil] at ht ⊢
    refine Served.block (raisePlain user code (k := (847, 888)) (by simp) (by omega) ht)
      fun u hu => ?_
    exact (failRun tools hu (of_decide_eq_true rfl) (by simp)
      (fun t ht => leaveKey user code (k := 888) (by simp) ht canonical)
      (by omega) (by omega)).mono fun _ done => done.weaken small
  rw [ite_eq_right nil] at ht ⊢
  obtain ⟨loaded, two, fine⟩ := facts nil
  by_cases unknown : key.length ≠ 32 ∧ discourages start q.vm
  · rw [ite_eq_left unknown] at ht ⊢
    refine Served.block (raiseUnknown user code (by omega) ht) fun u hu => ?_
    exact (failRun tools hu (of_decide_eq_true rfl) (by simp)
      (fun t ht => leaveKey user code (k := 789) (by simp) ht canonical)
      (by omega) (by omega)).mono fun _ done => done.weaken small
  rw [ite_eq_right unknown] at ht ⊢
  refine Served.block (choose code ht loaded two (fine unknown)
    (lt_of_le_of_lt sigs.room.1 q.sigCap.isLt)) fun u ⟨hu, loaded, two⟩ => ?_
  by_cases empty : sig = []
  · rw [ite_eq_left empty] at hu ⊢
    exact .done ⟨⟨hu.run, loaded.engine⟩,
      (hu.locals.forget (l' := kept q link sig) (by simp)).weaken (Nat.zero_le _)⟩
  rw [ite_eq_right empty] at hu ⊢
  rw [signCost, ite_eq_right empty] at room ⊢
  simpa using checkRun tools code hu loaded two keys sigs full check cache empty canonical deep
    (by omega)

/-- Every run from the end of the pops reaches the answer of the BIP342 rule. The
budget `w` is the validation weight that is left for the input. -/
theorem tapscriptRun (entry : Entry sp g q sig s)
    (h : GoLocals writerAssert p H ⟨sp, depth, 1104⟩ g I s.mem s.mem opArea (popped q link key) 0
      s.mem)
    (tools : CallTools p lib H (depth - 496) I s.mem e fee most) (code : Linked p I s.mem opText)
    (keys : SliceReg (fun x => p.readable x ∧ I x) s.mem q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) s.mem q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I s.mem q.vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I s.mem sc)
    (budget : Budget p H ⟨sp, depth, 1104⟩ I s.mem x w) (canonical : link.toNat < 2 ^ 47)
    (deep : 16 ≤ e ∧ e + 608 ≤ depth) (room : signCost H fee ext annex sig ≤ H.room s.mem) :
    Served p lib (fun t =>
      Answered p H sp g depth I s.mem (charged s.mem x w sig) q link sig
        (tapscriptCheck w.toInt (discourages s.mem q.vm) (accepts ctx annex key sig (some ext)) sig
          key) (signCost H fee ext annex sig) t ∧
      (sig = [] ∨ 50 ≤ w.toInt →
        Budget p H ⟨sp, depth, 1104⟩ I t.mem x (remaining w sig))) s := by
  have user := tools.build.parse.user
  have short : sig.length < 2 ^ 64 := lt_of_le_of_lt sigs.room.1 q.sigCap.isLt
  refine Served.mono (post := Answered p H sp g depth I s.mem (charged s.mem x w sig) q link sig
    (tapscriptCheck w.toInt (discourages s.mem q.vm) (accepts ctx annex key sig (some ext)) sig key)
    (signCost H fee ext annex sig)) ?_ fun t done => ⟨done, fun enough =>
      (budget.charged enough).now done.2 (by change ∀ r ∈ opArea, r.1 + r.2 ≤ 1104; decide)⟩
  refine Served.block (save user code entry h) fun t ⟨ht, regs⟩ => ?_
  refine Served.block (select user code ht regs check.select) fun t ⟨before, ht⟩ => ?_
  refine (fourRounds (fun t n small h => clear user code small h) ht).bind fun u hu => ?_
  refine Served.block (route user code hu before check.select short) fun v ⟨hv, loaded, v2⟩ => ?_
  unfold charged
  by_cases empty : sig = []
  · rw [ite_eq_left empty] at hv ⊢
    exact keyRun tools code hv loaded keys sigs full check cache canonical deep room (.inl empty)
  rw [ite_eq_right empty] at hv ⊢
  have left : H.room (tallied s.mem x (w - 50)) = H.room s.mem :=
    (H.view s.mem _ (budget.spare s.mem (w - 50))).2
  refine Served.block (tally user code hv loaded v2 budget) fun y ⟨hy, loaded⟩ => ?_
  by_cases small : w.toInt < 50
  · rw [ite_eq_left small] at hy
    unfold tapscriptCheck
    rw [ite_eq_left ⟨empty, small⟩]
    refine Served.block (raisePlain user code (k := (588, 629)) (by simp) (by omega) hy)
      fun z hz => ?_
    have price : 0 + H.charge 24 ≤ signCost H fee ext annex sig := error_signCost
    exact (failRun tools hz (of_decide_eq_true rfl) (by simp)
      (fun t ht => leaveBudget user code ht canonical) (by omega)
      (by omega)).mono fun _ done => done.weaken price
  rw [ite_eq_right small] at hy
  exact keyRun tools code hy loaded keys sigs full check cache canonical deep (by omega)
    (.inr (by omega))

end BtcLean.Impl.ISA.X86.OpTapscript
