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

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link x : Word}
  {depth cost e fee most : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {q : SigParse.Args} {sig key : List UInt8} {ctx : SpendContext} {w : BitVec 32}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension}

/-- The opcode converts an error that it built and returns it. -/
private theorem failRun (tools : OpTools p lib H (depth - 496) I start e fee most) {b : Word}
    (h : InOp p H sp g depth I start first (Calls TokenizerImages.btcdAMD64ConvTBase b sp g)
      (held q link sig key) cost s)
    (args : s.regs 0 = SpendImages.btcdAMD64ScriptErrorTypeBase ∧ s.regs 3 = sp + word 1016)
    (leave : ∀ t, InOp p H sp g depth I start first (Runs b sp g) (held q link sig key)
      (cost + H.charge 24) t → CheckedArrives p t fun u =>
        Runs link (sp + word 1064) g u ∧ u.regs 0 ≠ 0 ∧ u.mem = t.mem)
    (deep : 8 + e ≤ depth) (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib
      (Answered p H sp g depth I start first q link sig none (cost + H.charge 24)) s :=
  h.convert (tools.build.parse.texts _ (by simp)) tools.build.parse.type tools.build.parse.errors
    deep args.1 args.2 (by decide) (by decide) (of_decide_eq_true rfl) (by decide) room
    fun t ht => Served.block (leave t ht) fun u ⟨ur, u0, um⟩ => .done ⟨⟨ur, u0⟩, by
      rw [um]
      exact ht.locals.forget (l' := kept q link sig) (by simp)⟩

/-- The rules for the key and the signature check, after the charge. -/
private theorem keyRun (tools : OpTools p lib H (depth - 496) I start e fee most)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 692) sp g) (held q link sig key) 0 s)
    (loaded : Loaded q sig s.regs)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I start q.vm x ctx annex ext key sig most)
    (canonical : link.toNat < 2 ^ 47) (deep : 16 ≤ e ∧ e + 608 ≤ depth)
    (room : opCost H fee ext annex ≤ H.room first) (enough : sig = [] ∨ 50 ≤ w.toInt) :
    Served p lib (Answered p H sp g depth I start first q link sig
      (tapscriptCheck w.toInt (discourages start q.vm) (accepts ctx annex key sig (some ext)) sig
        key) (opCost H fee ext annex)) s := by
  have user := tools.build.parse.user
  have code := tools.code
  have small : 0 + H.charge 24 ≤ opCost H fee ext annex := by
    unfold opCost
    omega
  unfold tapscriptCheck
  rw [ite_eq_right fun no => absurd (enough.resolve_left no.1) (by omega)]
  refine Served.block (rules user code h loaded check.flags
    (lt_of_le_of_lt keys.room q.keyCap.isLt)) fun t ⟨ht, facts⟩ => ?_
  unfold ruled at ht
  by_cases nil : key = []
  · rw [ite_eq_left nil] at ht ⊢
    refine Served.block (raisePlain user code (k := (847, 888)) (by simp) (by omega) ht)
      fun u ⟨hu, args⟩ => ?_
    exact (failRun tools hu args (fun t ht => leaveKey user code (k := 888) (by simp) ht canonical)
      (by omega) (by omega)).mono fun _ done => done.weaken small
  rw [ite_eq_right nil] at ht ⊢
  obtain ⟨loaded, two, fine⟩ := facts nil
  by_cases unknown : key.length ≠ 32 ∧ discourages start q.vm
  · rw [ite_eq_left unknown] at ht ⊢
    refine Served.block (raiseUnknown user code (by omega) ht) fun u ⟨hu, args⟩ => ?_
    exact (failRun tools hu args (fun t ht => leaveKey user code (k := 789) (by simp) ht canonical)
      (by omega) (by omega)).mono fun _ done => done.weaken small
  rw [ite_eq_right unknown] at ht ⊢
  refine Served.block (choose code ht loaded two (fine unknown)
    (lt_of_le_of_lt sigs.room q.sigCap.isLt)) fun u ⟨hu, loaded, two⟩ => ?_
  by_cases empty : sig = []
  · rw [ite_eq_left empty] at hu ⊢
    exact .done ⟨⟨hu.run, loaded.engine⟩,
      (hu.locals.forget (l' := kept q link sig) (by simp)).weaken (Nat.zero_le _)⟩
  rw [ite_eq_right empty] at hu ⊢
  simpa using checkRun tools hu loaded two keys sigs full check empty canonical deep
    (by omega)

/-- Every run from the end of the pops reaches the answer of the BIP342 rule. The
budget `w` is the validation weight that is left for the input. -/
theorem tapscriptRun (entry : Entry sp g q sig s)
    (h : GoLocals writerAssert p H ⟨sp, depth, 1104⟩ g I s.mem s.mem opArea (popped q link key) 0
      s.mem)
    (tools : OpTools p lib H (depth - 496) I s.mem e fee most)
    (keys : SliceReg (fun x => p.readable x ∧ I x) s.mem q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) s.mem q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I s.mem q.vm x ctx annex ext key sig most)
    (budget : Budget p H ⟨sp, depth, 1104⟩ I s.mem x w) (canonical : link.toNat < 2 ^ 47)
    (deep : 16 ≤ e ∧ e + 608 ≤ depth) (room : opCost H fee ext annex ≤ H.room s.mem) :
    Served p lib (fun t =>
      Answered p H sp g depth I s.mem (charged s.mem x w sig) q link sig
        (tapscriptCheck w.toInt (discourages s.mem q.vm) (accepts ctx annex key sig (some ext)) sig
          key) (opCost H fee ext annex) t ∧
      (sig = [] ∨ 50 ≤ w.toInt →
        Budget p H ⟨sp, depth, 1104⟩ I t.mem x (remaining w sig))) s := by
  have user := tools.build.parse.user
  have code := tools.code
  have short : sig.length < 2 ^ 64 := lt_of_le_of_lt sigs.room q.sigCap.isLt
  refine Served.mono (post := Answered p H sp g depth I s.mem (charged s.mem x w sig) q link sig
    (tapscriptCheck w.toInt (discourages s.mem q.vm) (accepts ctx annex key sig (some ext)) sig key)
    (opCost H fee ext annex)) ?_ fun t done => ⟨done, fun enough =>
      (budget.charged enough).now done.2 (by change ∀ r ∈ opArea, r.1 + r.2 ≤ 1104; decide)⟩
  refine Served.block (save user code entry h) fun t ⟨ht, regs⟩ => ?_
  refine Served.block (select user code ht regs check.select) fun t ⟨ht, loaded, t2, t10⟩ => ?_
  refine (fourRounds (R := Clearing p H sp g depth I s.mem s.mem q link sig key 0)
    (fun t n small h => clear user code small h) ⟨ht, loaded, t2, t10⟩).bind fun u hu => ?_
  refine Served.block (route user code hu check.select short) fun v ⟨hv, loaded, v2⟩ => ?_
  unfold charged
  by_cases empty : sig = []
  · rw [ite_eq_left empty] at hv ⊢
    exact keyRun tools hv loaded keys sigs full check canonical deep room (.inl empty)
  rw [ite_eq_right empty] at hv ⊢
  have left : H.room (tallied s.mem x (w - 50)) = H.room s.mem :=
    (H.view s.mem _ (budget.spare s.mem (w - 50))).2
  refine Served.block (tally user code hv loaded v2 budget) fun y ⟨hy, loaded⟩ => ?_
  by_cases small : w.toInt < 50
  · rw [ite_eq_left small] at hy
    unfold tapscriptCheck
    rw [ite_eq_left ⟨empty, small⟩]
    refine Served.block (raisePlain user code (k := (588, 629)) (by simp) (by omega) hy)
      fun z ⟨hz, args⟩ => ?_
    have price : 0 + H.charge 24 ≤ opCost H fee ext annex := by
      unfold opCost
      omega
    exact (failRun tools hz args (fun t ht => leaveBudget user code ht canonical) (by omega)
      (by omega)).mono fun _ done => done.weaken price
  rw [ite_eq_right small] at hy
  exact keyRun tools hy loaded keys sigs full check canonical deep (by omega) (.inr (by omega))

end BtcLean.Impl.ISA.X86.OpTapscript
