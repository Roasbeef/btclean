import BtcLean.Impl.ISA.TapscriptCheck
import BtcLean.Impl.ISA.X86.OpTapscriptTools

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
    | none => Runs link (sp + word 1064) g t ∧ t.regs 0 ≠ 0
    | some false => Runs (checkSig + 956) sp g t ∧ t.regs 9 = q.vm
    | some true => Tested sp g q sig 1 t) ∧
  GoLocals writerAssert p H ⟨sp, depth, 1104⟩ g I start first opArea (kept q link sig) cost t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link x o : Word}
  {depth cost e fee most : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {q : SigParse.Args} {sig key : List UInt8} {area : List (Nat × Nat)} {ctx : SpendContext}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension}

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
  refine Served.block (copyStart code h) fun t ⟨_, ht⟩ => ?_
  refine (fourRounds (fun t n small h => copyFirst user code small h) ht).bind fun u hu => ?_
  refine Served.block (copyNext user code hu) fun v ⟨one, hv⟩ => ?_
  refine (fourRounds (fun t n small h => copySecond user code small h) hv).bind fun w hw => ?_
  exact Served.block (copyEnd user code hw) fun y ⟨two, hy, y0, _⟩ =>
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

/-- After the verify method the opcode has its answer. -/
theorem settle (tools : OpTools p lib H (depth - 496) I start e fee most)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 2331) sp g) (kept q link sig) cost s)
    {bit : Bool} (at_ : s.regs 0 &&& 0xff = if bit then 1 else 0)
    (select : Tapscript (fun x => p.readable x ∧ I x) start q.vm x) (short : sig.length < 2 ^ 64)
    (signed : sig ≠ []) (canonical : link.toNat < 2 ^ 47) (deep : 8 + e ≤ depth)
    (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib (Answered p H sp g depth I start first q link sig (if bit then some true else none)
      (cost + H.charge 24)) s := by
  have user := tools.build.parse.user
  have code := tools.code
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
    refine Served.block (refuse user code ⟨test, locals⟩ select short signed (by omega))
      fun u ⟨hu, u0, u3⟩ => ?_
    refine hu.convert (tools.build.parse.texts _ (by simp)) tools.build.parse.type
      tools.build.parse.errors deep u0 u3 (by decide) (by decide) (of_decide_eq_true rfl)
      (by decide) room fun v hv => ?_
    refine Served.block (leaveRefusal user code hv canonical) fun w ⟨wr, w0, wm⟩ =>
      .done ⟨⟨wr, w0⟩, ?_⟩
    rw [wm]
    exact hv.locals

/-- The opcode checks a signature that is not empty under a key that passed the
length rules. -/
theorem checkRun (tools : OpTools p lib H (depth - 496) I start e fee most)
    (h : InOp p H sp g depth I start first (Runs (checkSig + 1132) sp g) (held q link sig key) cost
      s) (loaded : Loaded q sig s.regs) (two : s.regs 2 = word key.length)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I start q.vm x ctx annex ext key sig most) (signed : sig ≠ [])
    (canonical : link.toNat < 2 ^ 47) (deep : 16 ≤ e ∧ e + 608 ≤ depth)
    (room : cost + opCost H fee ext annex ≤ H.room first) :
    Served p lib (Answered p H sp g depth I start first q link sig
      (if key.length = 32 ∧ ¬accepts ctx annex key sig (some ext) then none else some true)
      (cost + opCost H fee ext annex)) s := by
  unfold opCost at room ⊢
  have user := tools.build.parse.user
  have code := tools.code
  have short : sig.length < 2 ^ 64 := lt_of_le_of_lt sigs.room q.sigCap.isLt
  refine Served.block (prepare code h loaded two) fun t ⟨ht, hold, t10, t11⟩ => ?_
  refine (fourRounds (R := Wiping p H sp g depth I start first q link sig key cost)
    (fun t n small h => wipe user code small h) ⟨ht, hold, t10, t11⟩).bind fun u hu => ?_
  refine Served.block (construct user code (by omega) hu) fun u ⟨hu, args⟩ => ?_
  have fu := hu.locals.frame
  have same : ∀ y, (p.readable y ∧ I y) → u.mem y = start y := fun y h => fu.same y h.2
  obtain ⟨a0, a3, a1, a7, a6, a8, a9⟩ := args
  refine (makerRun (S := sp) (D := depth) (key := key) (sig := sig) (annex := annex) (ext := ext)
    (tools.now fu).maker (by rw [a0, a3, a1]; exact keys.kept same fun _ => id)
    (by rw [a7, a6, a8]; exact sigs.kept same fun _ => id)
    (by rw [a9]; exact check.engine.kept same) check.short (by rw [a0]; exact full) hu.run
    (fu.enter (d := depth) (top := 344) (Nat.le_refl _) (by change 344 ≤ 1104; decide)).rebase
    hu.locals.cached (by omega) (by have := hu.locals.effect.grown.room; omega)).bind
    fun v ⟨back, made, effect⟩ => ?_
  rw [a9] at made
  have zero : GoLocals.parts ⟨sp, depth, 1104⟩ [(0, 344)] = [(sp, 344)] :=
    congrArg (fun a => [(a, 344)]) (BitVec.add_zero sp)
  have hv : InOp p H sp g depth I start first (Runs (checkSig + 1221) sp g) (kept q link sig)
      (cost + buildCost H fee) v :=
    ⟨back, (hu.locals.forget (l' := kept q link sig) (by simp)).step (os := [])
      (rs := [(0, 344)]) (by rw [List.nil_append, zero]; exact effect) (fun _ no => by cases no)
      (of_decide_eq_true rfl) (by decide)
      (by change ∀ r ∈ [(0, 344)], r.1 + r.2 ≤ 1104; decide)⟩
  have fv := hv.locals.frame
  have low : GoFrame p H ⟨sp, depth, 1104⟩ g I start v.mem := fv
  have judged {y z : State} {bit : Bool} {more : Nat}
      (hy : InOp p H sp g depth I start first (Calls dispatch (checkSig + 2331) sp g)
        (kept q link sig) (cost + buildCost H fee) y) (run : Runs (checkSig + 2331) sp g z)
      (at_ : z.regs 0 &&& 0xff = if bit then 1 else 0)
      (effect : GoEffect p writerAssert H sp [(sp, 8)] more y.mem z.mem)
      (le : more ≤ scriptCost H fee ext annex) :
      Served p lib (Answered p H sp g depth I start first q link sig
        (if bit then some true else none)
        (cost + (buildCost H fee + scriptCost H fee ext annex + H.charge 24))) z := by
    have part : GoLocals.parts ⟨sp, depth, 1104⟩ [(0, 8)] = [(sp, 8)] :=
      congrArg (fun a => [(a, 8)]) (BitVec.add_zero sp)
    have hz : InOp p H sp g depth I start first (Runs (checkSig + 2331) sp g) (kept q link sig)
        (cost + buildCost H fee + more) z :=
      ⟨run, hy.locals.step (os := []) (rs := [(0, 8)])
        (by rw [List.nil_append, part]; exact effect) (fun _ no => by cases no)
        (of_decide_eq_true rfl) (by decide)
        (by change ∀ r ∈ [(0, 8)], r.1 + r.2 ≤ 1104; decide)⟩
    exact (settle tools hz at_ check.select short signed canonical (by omega) (by omega)).mono
      fun _ done => done.weaken (by omega)
  unfold Made at made
  by_cases size : key.length = 32
  · rw [ite_eq_left size] at made
    unfold accepts
    cases result : parsed key sig with
    | none =>
      rw [result] at made
      rw [ite_eq_left ⟨size, by simp⟩]
      refine (copyRun user code hv).bind fun w ⟨hw, w0, _⟩ => ?_
      rw [ite_eq_right made] at hw
      have joined := hv.locals.step (os := []) (rs := copies) hw.locals.effect
        (fun _ no => by cases no) (of_decide_eq_true rfl) (by decide)
        (by change ∀ r ∈ copies, r.1 + r.2 ≤ 1104; decide)
      refine Served.block (giveUp user code hw canonical) fun y ⟨yr, y0, ym⟩ =>
        .done ⟨⟨yr, (y0.trans w0).trans_ne made⟩, ?_⟩
      rw [ym]
      exact joined.weaken (by omega)
    | some found =>
      obtain ⟨kind, body⟩ := found
      rw [result] at made
      obtain ⟨fine, o, own, free, record⟩ := made
      refine (passRun user code hv fine (by omega)).bind fun y ⟨hy, y0, moves, words⟩ => ?_
      have fy := hy.locals.frame
      have given := check.given kind body result
      rw [check.engine.args same] at record
      replace own := own.taller fu free fun _ => id
      have base : GoFrame p H ⟨sp, depth, 1104⟩ g (Among I [(o, 160)]) v.mem v.mem :=
        fv.sources fun r mem => by
          obtain rfl := List.mem_singleton.mp mem
          exact .owned own
      have still : ∀ a, (p.readable a ∧ Among I [(o, 160)] a) → y.mem a = v.mem a := by
        refine fun a h => (base.after moves fun a mem r one => ?_).same a h.2
        obtain ⟨c, inner, rfl⟩ := List.mem_map.mp one
        exact base.spare ((by decide : ∀ c ∈ copies, c.1 + c.2 ≤ 1104) c inner) a mem
      have lent : GoFrame p H ⟨sp, depth, 8⟩ g (Among I [(sp + word 424, 288), (o, 160)]) y.mem
          y.mem :=
        (fy.enter (d := depth) (top := 8) (Nat.le_refl _) (by change 8 ≤ 1104; decide)).sources
          fun r mem => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
            rcases mem with rfl | rfl
            · exact .slot fy (Nat.le_refl _) (by decide) (by change 424 + 288 ≤ 1104; decide)
            exact (Source.owned (own.after moves.grown)).enter fy (Nat.le_refl _)
              (by change 8 ≤ 1104; decide)
      obtain ⟨tag, leaf, copy⟩ := record.copy (b := sp + word 424)
        (Q := fun a => p.readable a ∧ Among I [(sp + word 424, 288), (o, 160)] a) still
        (fun a h => ⟨h.1, h.2.imp_right fun ⟨r, mem, near⟩ => ⟨r, .tail _ mem, near⟩⟩)
        (Among.span (r := (sp + word 424, 288))
          (fy.held.high fy.held.read (by change 424 + 288 ≤ 1104; decide)) (.head _))
        (by
          have := fy.aligned
          dsimp only at this
          rw [BitVec.toNat_add]
          change (sp.toNat + 424) % 2 ^ 64 % 8 = 0
          omega)
        fun i small => by
          have := words i small
          rwa [Nat.zero_add, word, BitVec.ofNat_add, ← BitVec.add_assoc] at this
      refine (dispatchRun (D := depth) (e := e) (fee := fee) (most := most) (i := ctx.index)
        (outs := ctx.spentOutputs) (tx := ctx.tx) (hashKind := kind) (key := key) (sig := body)
        (annex := annex) (ext := ext) (v := engineArgs start q.vm kind) (tools.widen fy).method
        (by
          rw [y0]
          exact ⟨by have := leaf.1.1; omega, fun i hi => leaf.1.2 i (by omega)⟩)
        (by rw [y0]; exact tag) (by rw [y0]; exact leaf) (by rw [y0]; exact copy)
        (given.kept fy.same fun _ => .inl)
        (check.body.trans (given.tx.body fun a mem => fy.same a mem.2).symm) check.long
        ⟨check.short.1, by
          obtain ⟨rfl, -⟩ := parsed_body result
          rw [List.length_take]
          have := check.short.2
          omega⟩ hy.run lent hy.locals.cached ⟨deep.1, by omega⟩
        (by have := hy.locals.effect.grown.room; omega)).bind fun z ⟨run, bit, effect⟩ => ?_
      refine (judged hy run bit effect (Nat.le_refl _)).mono fun _ done => ?_
      have rule (b : Bool) : (if b then some true else none) =
          if key.length = 32 ∧ ¬b then none else some true := by cases b <;> simp [size]
      exact rule _ ▸ done
  rw [ite_eq_right size] at made
  rw [ite_eq_right fun no => size no.1]
  refine (passRun user code hv made.1 (by omega)).bind fun y ⟨hy, y0, moves, words⟩ => ?_
  have fy := hy.locals.frame
  have lent : GoFrame p H ⟨sp, depth, 8⟩ g (Among I [(sp + word 424, 288)]) y.mem y.mem :=
    (fy.enter (d := depth) (top := 8) (Nat.le_refl _) (by change 8 ≤ 1104; decide)).sources
      fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact .slot fy (Nat.le_refl _) (by decide) (by change 424 + 288 ≤ 1104; decide)
  have span := Among.span (I := I) (os := [(sp + word 424, 288)]) (r := (sp + word 424, 288))
    (fy.held.high fy.held.read (by change 424 + 288 ≤ 1104; decide)) (.head _)
  have tag : readLE y.mem (sp + word 424) 1 = 4 := by
    refine (same_byte ((words 0 (by decide)).trans ?_)).trans made.2
    rw [show sp + word (0 + 8 * 0) = sp from BitVec.add_zero _]
  refine (unknownRun (D := depth) user (tools.widen fy).method.text
    (by
      rw [y0]
      exact ⟨by have := span.1; omega, fun i hi => span.2 i (by omega)⟩)
    (by rw [y0]; exact tag) hy.run lent hy.locals.cached (by omega)).bind
    fun z ⟨run, bit, effect⟩ => ?_
  exact judged (bit := true) hy run bit effect (Nat.zero_le _)

end BtcLean.Impl.ISA.X86.OpTapscript
