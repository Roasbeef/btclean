import BtcLean.Impl.ISA.X86.OpTapscriptVerdict
import BtcLean.Impl.ISA.X86.TapscriptCalls

/-!
  # The answer of btcd's tapscript CHECKSIG on x86-64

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

namespace BtcLean.Impl.ISA.X86.OpTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Tested)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

/-- What the opcode does with the answer of a check. Without an answer it returns
an error to its caller. The answer false leads to the push of an empty item, and
the answer true to the common test. -/
def Answered (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : SigParse.Args) (link : Word) (sig : List UInt8)
    (answer : Option Bool) (cost : Nat) (t : State) : Prop :=
  (match answer with
    | none => Fails 1064 sp g link t
    | some false => Runs (checkSig + 956) sp g t ∧ t.regs 9 = q.vm
    | some true => Tested sp g q sig 1 t) ∧
  GoLocals writerAssert p H ⟨sp, depth, 1104⟩ g I start first opArea (kept q link sig) cost t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link x b sc : Word}
  {depth cost e fee most : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {q : SigParse.Args} {sig key : List UInt8} {area : List (Nat × Nat)} {ctx : SpendContext}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension} {l : Fields}

/-- A larger cost is also a bound. -/
theorem Answered.weaken {answer : Option Bool} {more : Nat}
    (h : Answered p H sp g depth I start first q link sig answer cost s) (le : cost ≤ more) :
    Answered p H sp g depth I start first q link sig answer more s := ⟨h.1, h.2.weaken le⟩

/-- Both copies together move the 36 words of the constructor's result. -/
theorem copyRun (user : Canonical p) (code : Linked p I start opText)
    (h : ReadyIn 1104 area p H sp g depth I start first (Runs (checkSig + 1221) sp g)
      (kept q link sig) cost s) :
    Served p lib (fun u =>
      ReadyIn 1104 copies p H sp g depth I start s.mem
        (Runs (if s.regs 0 = 0 then checkSig + 1404 else checkSig + 1431) sp g) (kept q link sig) 0
        u ∧ u.regs 0 = s.regs 0 ∧
      ∀ i < 36, readLE u.mem (sp + word (424 + 8 * i)) 8 =
        readLE s.mem (sp + word (0 + 8 * i)) 8) s := by
  refine Served.block (copyStart code h) fun t ht => ?_
  refine (fourRounds (fun t n small h => copyFirst user code small h) ht).bind fun u hu => ?_
  refine Served.block (copyNext user code hu) fun v ⟨one, hv⟩ => ?_
  refine (fourRounds (fun t n small h => copySecond user code small h) hv).bind fun w hw => ?_
  exact Served.block (copyEnd user code hw) fun y ⟨two, hy, y0⟩ =>
    .done ⟨hy, y0, fun i small => (two.done i small).trans (one.done i small)⟩

/-- Without an error the opcode calls the verify method on a copy of the
constructor's result. -/
theorem passRun (user : Canonical p) (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 1221) sp g) (kept q link sig) cost s)
    (fine : s.regs 0 = 0) (deep : 8 ≤ depth) :
    Served p lib (fun u =>
      InOp p H sp g depth I start first (Calls dispatch (checkSig + 2331) sp g) (kept q link sig)
        cost u ∧ u.regs 0 = sp + word 424 ∧
      GoEffect p writerAssert H sp (GoLocals.parts ⟨sp, depth, 1104⟩ copies) 0 s.mem u.mem ∧
      ∀ i < 36, readLE u.mem (sp + word (424 + 8 * i)) 8 =
        readLE s.mem (sp + word (0 + 8 * i)) 8) s := by
  refine (copyRun user code h).bind fun w ⟨hw, w0, words⟩ => ?_
  rw [ite_eq_left fine] at hw
  have here : ReadyIn 1104 [] p H sp g depth I start w.mem (Runs (checkSig + 1404) sp g)
      (kept q link sig) 0 w :=
    ⟨hw.run, hw.locals.frame, .refl, hw.locals.holds, hw.locals.inside, hw.locals.cached⟩
  refine Served.block (invoke user code here (w0.trans fine) deep) fun u ⟨hu, u0⟩ => .done ?_
  have moves : GoEffect p writerAssert H sp (GoLocals.parts ⟨sp, depth, 1104⟩ copies) 0 s.mem
      u.mem := hw.locals.effect.trans (hu.locals.effect.mono fun _ no => by cases no)
  refine ⟨⟨hu.run, h.locals.step (os := []) (rs := copies) moves (fun _ no => by cases no)
    (of_decide_eq_true rfl) (by decide) (by change ∀ r ∈ copies, r.1 + r.2 ≤ 1104; decide)⟩, u0,
    moves, fun i small => ?_⟩
  refine (hu.locals.effect.read (hw.locals.frame.slot (off := 424 + 8 * i) (k := 8) ?_)
    fun _ no => by cases no).trans (words i small)
  change 424 + 8 * i + 8 ≤ 1104
  omega

/-- The opcode converts an error that it built and returns it. -/
theorem failRun (tools : CallTools p lib H (depth - 496) I start e fee most)
    (h : Raises 1104 opArea p H sp g depth I start first l cost 1016 b s)
    (avoid : Avoid l [(0, 16)] 1104) (sub : ∀ f ∈ kept q link sig, f ∈ l)
    (leave : ∀ t, InOp p H sp g depth I start first (Runs b sp g) l (cost + H.charge 24) t →
      CheckedArrives p t fun u => Fails 1064 sp g link u ∧ u.mem = t.mem)
    (deep : 8 + e ≤ depth) (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib
      (Answered p H sp g depth I start first q link sig none (cost + H.charge 24)) s :=
  (failCall tools h (by decide) avoid (by decide) leave deep room).mono
    fun _ ⟨failed, locals⟩ => ⟨failed, locals.forget sub⟩

/-- After the verify method the opcode has its answer. -/
theorem settle (tools : CallTools p lib H (depth - 496) I start e fee most)
    (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 2331) sp g) (kept q link sig) cost s)
    {bit : Bool} (at_ : s.regs 0 &&& 0xff = if bit then 1 else 0)
    (select : Tapscript (fun x => p.readable x ∧ I x) start q.vm x) (short : sig.length < 2 ^ 64)
    (signed : sig ≠ []) (canonical : link.toNat < 2 ^ 47) (deep : 8 + e ≤ depth)
    (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib (Answered p H sp g depth I start first q link sig (if bit then some true else none)
      (cost + H.charge 24)) s := by
  have user := tools.build.parse.user
  refine Served.block (judge user code h) fun t ⟨tm, test⟩ => ?_
  have locals := h.locals
  rw [← tm] at locals
  cases bit with
  | true =>
    have one : (s.regs 0).truncate 8 = 1#8 := by
      rw [ite_eq_left rfl] at at_
      revert at_
      bv_decide
    rw [one] at test
    exact .done ⟨test, locals.weaken (Nat.le_add_right _ _)⟩
  | false =>
    have zero : (s.regs 0).truncate 8 = 0#8 := by
      rw [ite_eq_right (by decide)] at at_
      revert at_
      bv_decide
    rw [zero] at test
    exact Served.block (refuse user code ⟨test, locals⟩ select short signed (by omega))
      fun u hu => failRun tools hu (of_decide_eq_true rfl) (fun _ => id)
        (fun t ht => leaveRefusal user code ht canonical) deep room

/-- The opcode checks a signature that is not empty under a key that passed the
length rules. -/
theorem checkRun (tools : CallTools p lib H (depth - 496) I start e fee most)
    (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 1132) sp g) (held q link sig key) cost
      s) (loaded : Loaded q sig s.regs) (two : s.regs 2 = word key.length)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I start q.vm x ctx annex ext key sig most sc)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I start sc) (signed : sig ≠ [])
    (canonical : link.toNat < 2 ^ 47) (deep : 16 ≤ e ∧ e + 608 ≤ depth)
    (room : cost + checkCost H fee ext annex ≤ H.room first) :
    Served p lib (Answered p H sp g depth I start first q link sig
      (if key.length = 32 ∧ ¬accepts ctx annex key sig (some ext) then none else some true)
      (cost + checkCost H fee ext annex)) s := by
  unfold checkCost at room ⊢
  have user := tools.build.parse.user
  have short : sig.length < 2 ^ 64 := lt_of_le_of_lt sigs.room.1 q.sigCap.isLt
  refine Served.block (prepare code h loaded two) fun t ⟨⟨loaded, two⟩, ht⟩ => ?_
  refine (fourRounds (fun t n small h => wipe user code small h) ht).bind fun u hu => ?_
  refine Served.block (construct user code (by omega) hu loaded two)
    fun u ⟨hu, a0, a3, a1, a7, a6, a8, a9⟩ => ?_
  refine (buildCall tools (hu.forget (l' := kept q link sig) (by simp))
    (by rw [a0, a3, a1]; exact keys) (by rw [a7, a6, a8]; exact sigs) a9 (by rw [a0]; exact full)
    check (of_decide_eq_true rfl) (by decide) (by decide) (by omega) (by omega)).bind
    fun v ⟨hv, taken⟩ => ?_
  by_cases fine : v.regs 0 = 0
  · refine (passRun user code hv fine (by omega)).bind fun y ⟨hy, y0, moves, words⟩ => ?_
    rw [fine] at taken
    refine (verifyCallWith (c := 424) (copies := copies) tools hy y0 taken cache hv.locals.frame
      moves words (by decide) (by decide) (by decide) check (of_decide_eq_true rfl) (by decide)
      ⟨deep.1, by omega⟩ (by omega)).bind fun z ⟨hz, bit⟩ => ?_
    have rest {bit : Bool} (at_ : z.regs 0 &&& 0xff = if bit then 1 else 0) :=
      (settle tools code hz at_ check.select short signed canonical (by omega) (by omega)).mono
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
    (by change ∀ r ∈ copies, r.1 + r.2 ≤ 1104; decide)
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

end BtcLean.Impl.ISA.X86.OpTapscript
