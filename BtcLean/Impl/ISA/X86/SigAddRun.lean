import BtcLean.Impl.ISA.Spend.TapscriptRule
import BtcLean.Impl.ISA.X86.SigAddVerdict
import BtcLean.Impl.ISA.X86.TapscriptCalls

/-!
  # btcd's CHECKSIGADD opcode on x86-64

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

namespace BtcLean.Impl.ISA.X86.SigAdd

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend (tapscriptCheck)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpTapscript (Loaded)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

/-- What the opcode does with the answer of the rule. Without an answer it returns
an error to its caller. Otherwise it pushes the count. -/
def Answered (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : SigParse.Args) (link num : Word) (answer : Option Bool)
    (cost : Nat) (t : State) : Prop :=
  match answer with
  | none => Fails 1024 sp g link t ∧
      GoLocals writerAssert p H ⟨sp, depth, 1064⟩ g I start first addArea (kept q link num) cost
        t.mem
  | some bit => Pushes p H sp g depth I start first q link num cost bit t

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link num x b sc : Word}
  {depth cost e fee most : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {q : SigParse.Args} {sig key : List UInt8} {area : List (Nat × Nat)} {ctx : SpendContext}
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
private theorem copyRun (user : Canonical p) (code : Linked p I start addText)
    (h : ReadyIn 1064 area p H sp g depth I start first (Runs (sigAdd + 710) sp g)
      (kept q link num) cost s) :
    Served p lib (fun u =>
      ReadyIn 1064 copies p H sp g depth I start s.mem
        (Runs (if s.regs 0 = 0 then sigAdd + 905 else sigAdd + 1037) sp g) (kept q link num) 0 u ∧
      u.regs 0 = s.regs 0 ∧
      ∀ i < 36, readLE u.mem (sp + word (400 + 8 * i)) 8 =
        readLE s.mem (sp + word (0 + 8 * i)) 8) s := by
  refine Served.block (copyStart code h) fun t ht => ?_
  refine (fourRounds (fun t n small h => copyFirst user code small h) ht).bind fun u hu => ?_
  refine Served.block (copyNext user code hu) fun v ⟨one, hv⟩ => ?_
  refine (fourRounds (fun t n small h => copySecond user code small h) hv).bind fun w hw => ?_
  exact Served.block (copyEnd user code hw) fun y ⟨two, hy, y0⟩ =>
    .done ⟨hy, y0, fun i small => (two.done i small).trans (one.done i small)⟩

/-- Without an error the opcode calls the verify method on a copy of the
constructor's result. -/
private theorem passRun (user : Canonical p) (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 710) sp g) (kept q link num) cost s)
    (fine : s.regs 0 = 0) (deep : 8 ≤ depth) :
    Served p lib (fun u =>
      InAdd p H sp g depth I start first (Calls dispatch (sigAdd + 918) sp g) (kept q link num)
        cost u ∧ u.regs 0 = sp + word 400 ∧
      GoEffect p writerAssert H sp (GoLocals.parts ⟨sp, depth, 1064⟩ copies) 0 s.mem u.mem ∧
      ∀ i < 36, readLE u.mem (sp + word (400 + 8 * i)) 8 =
        readLE s.mem (sp + word (0 + 8 * i)) 8) s := by
  refine (copyRun user code h).bind fun w ⟨hw, w0, words⟩ => ?_
  rw [ite_eq_left fine] at hw
  have here : ReadyIn 1064 [] p H sp g depth I start w.mem (Runs (sigAdd + 905) sp g)
      (kept q link num) 0 w :=
    ⟨hw.run, hw.locals.frame, .refl, hw.locals.holds, hw.locals.inside, hw.locals.cached⟩
  refine Served.block (invoke user code deep here) fun u ⟨hu, u0⟩ => .done ?_
  have moves : GoEffect p writerAssert H sp (GoLocals.parts ⟨sp, depth, 1064⟩ copies) 0 s.mem
      u.mem := hw.locals.effect.trans (hu.locals.effect.mono fun _ no => by cases no)
  refine ⟨⟨hu.run, h.locals.step (os := []) (rs := copies) moves (fun _ no => by cases no)
    (of_decide_eq_true rfl) (by decide) (by change ∀ r ∈ copies, r.1 + r.2 ≤ 1064; decide)⟩, u0,
    moves, fun i small => ?_⟩
  refine (hu.locals.effect.read (hw.locals.frame.slot (off := 400 + 8 * i) (k := 8) ?_)
    fun _ no => by cases no).trans (words i small)
  change 400 + 8 * i + 8 ≤ 1064
  omega

/-- The opcode converts an error that it built and returns it. -/
private theorem failRun (tools : CallTools p lib H (depth - 496) I start e fee most)
    (h : Raises 1064 addArea p H sp g depth I start first l cost 984 b s)
    (avoid : Avoid l [(0, 16)] 1064) (sub : ∀ f ∈ kept q link num, f ∈ l)
    (leave : ∀ t, InAdd p H sp g depth I start first (Runs b sp g) l (cost + H.charge 24) t →
      CheckedArrives p t fun u => Fails 1024 sp g link u ∧ u.mem = t.mem)
    (deep : 8 + e ≤ depth) (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib
      (Answered p H sp g depth I start first q link num none (cost + H.charge 24)) s :=
  (failCall tools h (by decide) avoid (by decide) leave deep room).mono
    fun _ ⟨failed, locals⟩ => ⟨failed, locals.forget sub⟩

/-- After the verify method the opcode pushes the count or fails. -/
private theorem settle (tools : CallTools p lib H (depth - 496) I start e fee most)
    (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 918) sp g) (kept q link num) cost s)
    {bit : Bool} (at_ : s.regs 0 &&& 0xff = if bit then 1 else 0)
    (canonical : link.toNat < 2 ^ 47) (deep : 8 + e ≤ depth)
    (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib (Answered p H sp g depth I start first q link num (if bit then some true else none)
      (cost + H.charge 24)) s := by
  have user := tools.build.parse.user
  cases bit with
  | true =>
    exact Served.block (accept user code (by omega) h at_) fun t ht =>
      .done ⟨ht.1.weaken (Nat.le_add_right _ _), ht.2⟩
  | false =>
    exact Served.block (refuse user code (by omega) h at_) fun u hu =>
      failRun tools hu (of_decide_eq_true rfl) (fun _ => id)
        (fun t ht => leaveRefusal user code ht canonical) deep room

/-- The opcode checks a signature that is not empty under a key that passed the
length rules. -/
private theorem checkRun (tools : CallTools p lib H (depth - 496) I start e fee most)
    (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 626) sp g) (held q link num sig key)
      cost s) (loaded : Loaded q sig s.regs) (two : s.regs 2 = word key.length)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I start q.vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I start sc)
    (canonical : link.toNat < 2 ^ 47) (deep : 16 ≤ e ∧ e + 600 ≤ depth)
    (room : cost + checkCost H fee ext annex ≤ H.room first) :
    Served p lib (Answered p H sp g depth I start first q link num
      (if key.length = 32 ∧ ¬accepts ctx annex key sig (some ext) then none else some true)
      (cost + checkCost H fee ext annex)) s := by
  unfold checkCost at room ⊢
  have user := tools.build.parse.user
  refine Served.block (prepare code h loaded two) fun t ⟨⟨loaded, two⟩, ht⟩ => ?_
  refine (fourRounds (fun t n small h => wipe user code small h) ht).bind fun u hu => ?_
  refine Served.block (construct user code (by omega) hu loaded two)
    fun u ⟨hu, a0, a3, a1, a7, a6, a8, a9⟩ => ?_
  refine (buildCall tools (hu.forget (l' := kept q link num) (by simp))
    (by rw [a0, a3, a1]; exact keys) (by rw [a7, a6, a8]; exact sigs) a9 (by rw [a0]; exact full)
    check (of_decide_eq_true rfl) (by decide) (by decide) (by omega) (by omega)).bind
    fun v ⟨hv, taken⟩ => ?_
  by_cases fine : v.regs 0 = 0
  · refine (passRun user code hv fine (by omega)).bind fun y ⟨hy, y0, moves, words⟩ => ?_
    rw [fine] at taken
    refine (verifyCallWith (c := 400) (copies := copies) tools hy y0 taken cache hv.locals.frame
      moves words (by decide) (by decide) (by decide) check (of_decide_eq_true rfl) (by decide)
      deep (by omega)).bind fun z ⟨hz, bit⟩ => ?_
    have rest {bit : Bool} (at_ : z.regs 0 &&& 0xff = if bit then 1 else 0) :=
      (settle tools code hz at_ canonical (by omega) (by omega)).mono
        fun _ done => done.weaken (more := cost + (buildCost H fee + scriptCost H fee ext annex +
          H.charge 24)) (by omega)
    by_cases bad : key.length = 32 ∧ ¬accepts ctx annex key sig (some ext)
    · rw [ite_eq_left bad] at bit ⊢
      exact rest (bit := false) bit
    rw [ite_eq_right bad] at bit ⊢
    exact rest (bit := true) bit
  refine (copyRun user code hv).bind fun w ⟨hw, w0, _⟩ => ?_
  rw [ite_eq_right fine] at hw
  have joined := hv.locals.step (os := []) (rs := copies) hw.locals.effect
    (fun _ no => by cases no) (of_decide_eq_true rfl) (by decide)
    (by change ∀ r ∈ copies, r.1 + r.2 ≤ 1064; decide)
  obtain ⟨size, bad⟩ := not_not.mp fun no => fine (taken.fine.mpr no)
  have refused : ¬accepts ctx annex key sig (some ext) := by
    unfold accepts
    rw [bad]
    exact Bool.false_ne_true
  rw [ite_eq_left ⟨size, refused⟩]
  refine Served.block (giveUp user code hw (w0.trans_ne fine) canonical) fun y ⟨failed, ym⟩ =>
    .done ⟨failed, ?_⟩
  rw [ym]
  exact joined.weaken (by omega)

/-- The rules for the key and the signature check, after the charge. -/
private theorem keyRun (tools : CallTools p lib H (depth - 496) I start e fee most)
    (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 356) sp g) (held q link num sig key) 0
      s) (loaded : Loaded q sig s.regs)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I start q.vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I start sc)
    (canonical : link.toNat < 2 ^ 47) (deep : 16 ≤ e ∧ e + 600 ≤ depth)
    (room : signCost H fee ext annex sig ≤ H.room first) (enough : sig = [] ∨ 50 ≤ w.toInt) :
    Served p lib (Answered p H sp g depth I start first q link num
      (tapscriptCheck w.toInt (discourages start q.vm) (accepts ctx annex key sig (some ext)) sig
        key) (signCost H fee ext annex sig)) s := by
  have user := tools.build.parse.user
  have small : 0 + H.charge 24 ≤ signCost H fee ext annex sig := error_signCost
  unfold tapscriptCheck
  rw [ite_eq_right fun no => absurd (enough.resolve_left no.1) (by omega)]
  refine Served.block (rules user code h loaded check.flags
    (lt_of_le_of_lt keys.room.1 q.keyCap.isLt)) fun t ⟨ht, loaded, two⟩ => ?_
  unfold ruled at ht
  by_cases nil : key = []
  · rw [ite_eq_left nil] at ht ⊢
    refine Served.block (raisePlain user code (k := (511, 552)) (by simp) (by omega) ht)
      fun u hu => ?_
    exact (failRun tools hu (of_decide_eq_true rfl) (by simp)
      (fun t ht => leave user code (k := 552) (by simp) ht canonical) (by omega) (by omega)).mono
        fun _ done => done.weaken small
  rw [ite_eq_right nil] at ht ⊢
  by_cases unknown : key.length ≠ 32 ∧ discourages start q.vm
  · rw [ite_eq_left unknown] at ht ⊢
    refine Served.block (raiseUnknown user code (by omega) ht) fun u hu => ?_
    exact (failRun tools hu (of_decide_eq_true rfl) (by simp)
      (fun t ht => leave user code (k := 453) (by simp) ht canonical) (by omega) (by omega)).mono
        fun _ done => done.weaken small
  rw [ite_eq_right unknown] at ht ⊢
  refine Served.block (choose code ht loaded two
    (lt_of_le_of_lt sigs.room.1 q.sigCap.isLt)) fun u ⟨hu, loaded, two⟩ => ?_
  by_cases empty : sig = []
  · rw [ite_eq_left empty] at hu ⊢
    exact Served.block (skip user code (by omega) (hu.forget (l' := kept q link num) (by simp)))
      fun v hv => .done ⟨hv.1.weaken (Nat.zero_le _), hv.2⟩
  rw [ite_eq_right empty] at hu ⊢
  rw [signCost, ite_eq_right empty] at room ⊢
  simpa using checkRun tools code hu loaded two keys sigs full check cache canonical deep
    (by omega)

/-- Every run from the end of the last pop reaches the push of the count or the
return of an error, as the BIP342 rule says. The budget `w` is the validation
weight that is left for the input. -/
theorem sigAddRun
    (h : InAdd p H sp g depth I s.mem s.mem (Runs (sigAdd + 165) sp g) (popped q link num key) 0 s)
    (slice : s.regs 0 = q.sig ∧ s.regs 3 = word sig.length ∧ s.regs 1 = q.sigCap)
    (fine : s.regs 7 = 0) (tools : CallTools p lib H (depth - 496) I s.mem e fee most)
    (code : Linked p I s.mem addText)
    (keys : SliceReg (fun x => p.readable x ∧ I x) s.mem q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) s.mem q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I s.mem q.vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I s.mem sc)
    (budget : Budget p H ⟨sp, depth, 1064⟩ I s.mem x w) (canonical : link.toNat < 2 ^ 47)
    (deep : 16 ≤ e ∧ e + 600 ≤ depth) (room : signCost H fee ext annex sig ≤ H.room s.mem) :
    Served p lib (fun t =>
      Answered p H sp g depth I s.mem (charged s.mem x w sig) q link num
        (tapscriptCheck w.toInt (discourages s.mem q.vm) (accepts ctx annex key sig (some ext)) sig
          key) (signCost H fee ext annex sig) t ∧
      (sig = [] ∨ 50 ≤ w.toInt →
        Budget p H ⟨sp, depth, 1064⟩ I t.mem x (remaining w sig))) s := by
  have user := tools.build.parse.user
  refine Served.mono (post := Answered p H sp g depth I s.mem (charged s.mem x w sig) q link num
    (tapscriptCheck w.toInt (discourages s.mem q.vm) (accepts ctx annex key sig (some ext)) sig key)
    (signCost H fee ext annex sig)) ?_ fun t done => ⟨done, fun enough =>
      (budget.charged enough).now done.locals
        (by change ∀ r ∈ addArea, r.1 + r.2 ≤ 1064; decide)⟩
  refine Served.block (save user code h slice fine (lt_of_le_of_lt sigs.room.1 q.sigCap.isLt))
    fun v ⟨hv, slice, engine⟩ => ?_
  unfold charged
  by_cases empty : sig = []
  · rw [ite_eq_left empty] at hv ⊢
    exact keyRun tools code hv ⟨slice, engine empty⟩ keys sigs full check cache canonical deep
      room
      (.inl empty)
  rw [ite_eq_right empty] at hv ⊢
  have left : H.room (tallied s.mem x (w - 50)) = H.room s.mem :=
    (H.view s.mem _ (budget.spare s.mem (w - 50))).2
  refine Served.block (tally user code hv slice check.select budget) fun y ⟨hy, loaded⟩ => ?_
  by_cases small : w.toInt < 50
  · rw [ite_eq_left small] at hy
    unfold tapscriptCheck
    rw [ite_eq_left ⟨empty, small⟩]
    refine Served.block (raisePlain user code (k := (245, 286)) (by simp) (by omega) hy)
      fun z hz => ?_
    have price : 0 + H.charge 24 ≤ signCost H fee ext annex sig := error_signCost
    exact (failRun tools hz (of_decide_eq_true rfl) (by simp)
      (fun t ht => leave user code (k := 286) (by simp) ht canonical) (by omega) (by omega)).mono
        fun _ done => done.weaken price
  rw [ite_eq_right small] at hy
  exact keyRun tools code hy loaded keys sigs full check cache canonical deep (by omega)
    (.inr (by omega))

end BtcLean.Impl.ISA.X86.SigAdd
