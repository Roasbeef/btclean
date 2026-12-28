import BtcLean.Impl.ISA.RV64.OpTapscriptVerdict
import BtcLean.Impl.ISA.RV64.TapscriptCalls

/-!
  # The answer of btcd's tapscript CHECKSIG on RV64

  This module joins the verifier part of the opcode with its callees. It starts
  with a signature that is not empty and a key that passed the length rules. The
  opcode builds the verifier, copies it, calls the verify method and looks at
  the answer.

  Checked claims:
  * The opcode reaches the common test with the answer true exactly if the key
    is of an unknown type or the Schnorr check of Script accepts the signature.
  * In every other case the opcode returns an error.
  * Only the frame of the opcode and free heap memory change.
-/

namespace BtcLean.Impl.ISA.RV64.OpTapscript

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

/-- What the opcode does with the answer of a check. Without an answer it returns
an error to its caller. The answer false leads to the push of an empty item, and
the answer true to the common test. -/
def Answered (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : Operands) (link : Word) (sig : List UInt8) (answer : Option Bool)
    (cost : Nat) (t : State) : Prop :=
  match answer with
  | none => Fails 1056 sp g link t ∧
      GoLocals writerAssert p H ⟨sp, depth, 1104⟩ g I start first opArea (kept q link sig) cost
        t.mem
  | some false => t.regs 16 = q.vm ∧
      InOp p H sp g depth I start first (checkSig + 684) (kept q link sig) cost t
  | some true => Tested q sig true t.regs ∧
      InOp p H sp g depth I start first (checkSig + 2054) (kept q link sig) cost t

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link x o b sc : Word}
  {depth cost e fee most : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {q : Operands} {sig key : List UInt8} {area : List (Nat × Nat)} {ctx : SpendContext}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension} {l : Fields}

/-- The frame after every answer. -/
theorem Answered.locals {answer : Option Bool}
    (h : Answered p H sp g depth I start first q link sig answer cost s) :
    GoLocals writerAssert p H ⟨sp, depth, 1104⟩ g I start first opArea (kept q link sig) cost
      s.mem := by
  rcases answer with _ | _ | _
  · exact h.2
  · exact h.2.locals
  exact h.2.locals

/-- A larger cost is also a bound. -/
theorem Answered.weaken {answer : Option Bool} {more : Nat}
    (h : Answered p H sp g depth I start first q link sig answer cost s) (le : cost ≤ more) :
    Answered p H sp g depth I start first q link sig answer more s := by
  rcases answer with _ | _ | _
  · exact ⟨h.1, h.2.weaken le⟩
  · exact ⟨h.1, h.2.weaken le⟩
  exact ⟨h.1, h.2.weaken le⟩

/-- Both copies together move the 36 words of the constructor's result. -/
theorem copyRun (code : Linked p I start opText)
    (h : ReadyIn 1104 area p H sp g depth I start first (checkSig + 914) (kept q link sig) cost s) :
    Served p lib (fun u =>
      ReadyIn 1104 copies p H sp g depth I start s.mem
        (if s.regs 10 = 0 then checkSig + 1154 else checkSig + 1168) (kept q link sig) 0 u ∧
      u.regs 10 = s.regs 10 ∧
      ∀ i < 36, readLE u.mem (sp + word (432 + 8 * i)) 8 =
        readLE s.mem (sp + word (8 + 8 * i)) 8) s := by
  refine RV64.Served.block (copyStart code h) fun t ht => ?_
  refine (fourRounds (fun t n small h => copyFirst code small h) ht).bind fun u hu => ?_
  refine RV64.Served.block (copyNext code hu) fun v ⟨one, hv⟩ => ?_
  refine (fourRounds (fun t n small h => copySecond code small h) hv).bind fun w hw => ?_
  exact RV64.Served.block (copyEnd code hw) fun y ⟨two, hy, y10⟩ =>
    .done ⟨hy, y10, fun i small => (two.done i small).trans (one.done i small)⟩

/-- The opcode converts an error that it built and returns it. -/
theorem failRun (tools : CallTools p lib H (depth - 480) I start e fee most)
    (h : Raises 1104 opArea p H sp g depth I start first l cost 1024 b s) (even : b &&& ~~~1 = b)
    (avoid : Avoid l [(8, 16)] 1104) (sub : ∀ f ∈ kept q link sig, f ∈ l)
    (leave : ∀ t, InOp p H sp g depth I start first b l (cost + H.charge 24) t →
      CheckedArrives p t fun u => Fails 1056 sp g link u ∧ u.mem = t.mem)
    (deep : e ≤ depth) (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib
      (Answered p H sp g depth I start first q link sig none (cost + H.charge 24)) s :=
  (failCall tools h even (by decide) avoid (by decide) leave deep room).mono
    fun _ ⟨failed, locals⟩ => ⟨failed, locals.forget sub⟩

/-- After the verify method the opcode has its answer. -/
theorem settle (tools : CallTools p lib H (depth - 480) I start e fee most)
    (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (checkSig + 2048) (kept q link sig) cost s) {bit : Bool}
    (at_ : s.regs 10 &&& 0xff = if bit then 1 else 0)
    (select : Tapscript (fun x => p.readable x ∧ I x) start q.vm x) (line : q.vm.toNat % 8 = 0)
    (short : sig.length < 2 ^ 64) (signed : sig ≠ []) (even : link &&& ~~~1 = link)
    (deep : e ≤ depth) (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib (Answered p H sp g depth I start first q link sig (if bit then some true else none)
      (cost + H.charge 24)) s := by
  refine RV64.Served.block (judge code h at_) fun t ⟨ht, test⟩ => ?_
  cases bit with
  | true => exact .done ⟨test, ht.weaken (Nat.le_add_right _ _)⟩
  | false =>
    exact RV64.Served.block (refuse code ht test select line short signed) fun u hu =>
      failRun tools hu (by decide) (of_decide_eq_true rfl) (fun _ => id)
        (fun t ht => leaveRefusal code ht even) deep room

/-- The opcode checks a signature that is not empty under a key that passed the
length rules. -/
theorem checkRun (tools : CallTools p lib H (depth - 480) I start e fee most)
    (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (checkSig + 834) (held q link sig key) cost s)
    (loaded : Loaded q sig s.regs) (five : s.regs 5 = word key.length)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I start q.vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H e most fee I start sc) (signed : sig ≠ [])
    (even : link &&& ~~~1 = link) (deep : 8 ≤ e ∧ e + 568 ≤ depth)
    (room : cost + checkCost H fee ext annex ≤ H.room first) :
    Served p lib (Answered p H sp g depth I start first q link sig
      (if key.length = 32 ∧ ¬accepts ctx annex key sig (some ext) then none else some true)
      (cost + checkCost H fee ext annex)) s := by
  unfold checkCost at room ⊢
  have line := check.engine.2.2.2.1
  have short : sig.length < 2 ^ 64 := lt_of_le_of_lt sigs.room.1 q.sigCap.isLt
  refine RV64.Served.block (prepare code h loaded five) fun t ⟨⟨loaded, five⟩, ht⟩ => ?_
  refine (fourRounds (fun t n small h => wipe code small h) ht).bind fun u hu => ?_
  refine RV64.Served.block (construct code hu loaded five)
    fun u ⟨hu, u1, a0, a1, a2, a3, a4, a5, a6⟩ => ?_
  refine (buildCall tools (hu.forget (l' := kept q link sig) (by simp)) u1 (by decide)
    (by rw [a0, a1, a2]; exact keys) (by rw [a3, a4, a5]; exact sigs) a6 (by rw [a0]; exact full)
    check (of_decide_eq_true rfl) (by decide) (by decide) (by omega) (by omega)).bind
    fun v ⟨hv, taken⟩ => ?_
  refine (copyRun code hv).bind fun w ⟨hw, w10, words⟩ => ?_
  have joined := hv.locals.step (os := []) (rs := copies) hw.locals.effect
    (fun _ no => by cases no) (of_decide_eq_true rfl) (by decide)
    (by change ∀ r ∈ copies, r.1 + r.2 ≤ 1104; decide)
  by_cases fine : v.regs 10 = 0
  · rw [ite_eq_left fine] at hw
    refine RV64.Served.block (invoke code hw (w10.trans fine)) fun y ⟨hy, y1, y10, ym⟩ => ?_
    rw [fine] at taken
    rw [← ym] at joined words
    refine (verifyCall (c := 432) (copies := copies) tools
      (⟨hy.pc, hy.stack, hy.thread, joined⟩ :
        InOp p H sp g depth I start first dispatch (kept q link sig) (cost + buildCost H fee + 0) y)
      y1 (by decide) y10 taken cache hv.locals.frame hy.locals.effect words (by decide) (by decide)
      (by decide) check (of_decide_eq_true rfl) (by decide) deep (by omega)).bind
      fun z ⟨hz, bit⟩ => ?_
    have rest {bit : Bool} (at_ : z.regs 10 &&& 0xff = if bit then 1 else 0) :=
      (settle tools code hz at_ check.select line short signed even (by omega) (by omega)).mono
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

end BtcLean.Impl.ISA.RV64.OpTapscript
