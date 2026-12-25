import BtcLean.Impl.ISA.RV64.OpTapscriptTools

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
  | none => Fails sp g link t ∧
      GoLocals writerAssert p H ⟨sp, depth, 1104⟩ g I start first opArea (kept q link sig) cost
        t.mem
  | some false => t.regs 16 = q.vm ∧
      InOp p H sp g depth I start first (checkSig + 684) (kept q link sig) cost t
  | some true => Tested q sig true t.regs ∧
      InOp p H sp g depth I start first (checkSig + 2054) (kept q link sig) cost t

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link x o b : Word}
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

/-- Without an error the opcode calls the verify method on a copy of the
constructor's result. -/
theorem passRun (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (checkSig + 914) (kept q link sig) cost s)
    (fine : s.regs 10 = 0) :
    Served p lib (fun u =>
      InOp p H sp g depth I start first dispatch (kept q link sig) cost u ∧
      u.regs 1 = checkSig + 2048 ∧ u.regs 10 = sp + word 432 ∧
      GoEffect p writerAssert H sp (GoLocals.parts ⟨sp, depth, 1104⟩ copies) 0 s.mem u.mem ∧
      ∀ i < 36, readLE u.mem (sp + word (432 + 8 * i)) 8 =
        readLE s.mem (sp + word (8 + 8 * i)) 8) s := by
  refine (copyRun code h).bind fun w ⟨hw, w10, words⟩ => ?_
  rw [ite_eq_left fine] at hw
  refine RV64.Served.block (invoke code hw (w10.trans fine)) fun u ⟨hu, u1, u10, um⟩ => .done ?_
  exact ⟨⟨hu.pc, hu.stack, hu.thread, h.locals.step (os := []) (rs := copies) hu.locals.effect
    (fun _ no => by cases no) (of_decide_eq_true rfl) (by decide)
    (by change ∀ r ∈ copies, r.1 + r.2 ≤ 1104; decide)⟩, u1, u10, hu.locals.effect, by
      rw [um]
      exact words⟩

/-- The opcode converts an error that it built and returns it. -/
theorem failRun (tools : OpTools p lib H (depth - 480) I start e fee most)
    (h : Raises p H sp g depth I start first l cost b s) (even : b &&& ~~~1 = b)
    (avoid : Avoid l [(8, 16)] 1104) (sub : ∀ f ∈ kept q link sig, f ∈ l)
    (leave : ∀ t, InOp p H sp g depth I start first b l (cost + H.charge 24) t →
      CheckedArrives p t fun u => Fails sp g link u ∧ u.mem = t.mem)
    (deep : e ≤ depth) (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib
      (Answered p H sp g depth I start first q link sig none (cost + H.charge 24)) s := by
  obtain ⟨ready, ret, tag, at_⟩ := h
  exact ready.convert (tools.build.parse.texts _ (by simp)) (tools.build.parse.texts _ (by simp))
    tools.build.parse.type tools.build.parse.errors deep ret even tag at_ (by decide) (by decide)
    (by decide) avoid (by decide) room fun t ht =>
      RV64.Served.block (leave t ht) fun u ⟨failed, um⟩ => .done ⟨failed, by
        rw [um]
        exact ht.locals.forget sub⟩

/-- After the verify method the opcode has its answer. -/
theorem settle (tools : OpTools p lib H (depth - 480) I start e fee most)
    (h : InOp p H sp g depth I start first (checkSig + 2048) (kept q link sig) cost s) {bit : Bool}
    (at_ : s.regs 10 &&& 0xff = if bit then 1 else 0)
    (select : Tapscript (fun x => p.readable x ∧ I x) start q.vm x) (line : q.vm.toNat % 8 = 0)
    (short : sig.length < 2 ^ 64) (signed : sig ≠ []) (even : link &&& ~~~1 = link)
    (deep : e ≤ depth) (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib (Answered p H sp g depth I start first q link sig (if bit then some true else none)
      (cost + H.charge 24)) s := by
  have code := tools.code
  refine RV64.Served.block (judge code h at_) fun t ⟨ht, test⟩ => ?_
  cases bit with
  | true => exact .done ⟨test, ht.weaken (Nat.le_add_right _ _)⟩
  | false =>
    exact RV64.Served.block (refuse code ht test select line short signed) fun u hu =>
      failRun tools hu (by decide) (of_decide_eq_true rfl) (fun _ => id)
        (fun t ht => leaveRefusal code ht even) deep room

/-- The opcode checks a signature that is not empty under a key that passed the
length rules. -/
theorem checkRun (tools : OpTools p lib H (depth - 480) I start e fee most)
    (h : InOp p H sp g depth I start first (checkSig + 834) (held q link sig key) cost s)
    (loaded : Loaded q sig s.regs) (five : s.regs 5 = word key.length)
    (keys : SliceReg (fun x => p.readable x ∧ I x) start q.key (word key.length) q.keyCap key)
    (sigs : SliceReg (fun x => p.readable x ∧ I x) start q.sig (word sig.length) q.sigCap sig)
    (full : key.length = 32 → q.key ≠ 0)
    (check : TapscriptCheck p I start q.vm x ctx annex ext key sig most) (signed : sig ≠ [])
    (even : link &&& ~~~1 = link) (deep : 8 ≤ e ∧ e + 568 ≤ depth)
    (room : cost + opCost H fee ext annex ≤ H.room first) :
    Served p lib (Answered p H sp g depth I start first q link sig
      (if key.length = 32 ∧ ¬accepts ctx annex key sig (some ext) then none else some true)
      (cost + opCost H fee ext annex)) s := by
  unfold opCost at room ⊢
  have code := tools.code
  have line := check.engine.2.2.2.1
  have short : sig.length < 2 ^ 64 := lt_of_le_of_lt sigs.room q.sigCap.isLt
  refine RV64.Served.block (prepare code h loaded five) fun t ht => ?_
  refine (fourRounds (R := Wiping p H sp g depth I start first q link sig key cost)
    (fun t n small h => wipe code small h) ht).bind fun u hu => ?_
  refine RV64.Served.block (construct code hu) fun u ⟨hu, u1, args⟩ => ?_
  have fu := hu.locals.frame
  have same : ∀ y, (p.readable y ∧ I y) → u.mem y = start y := fun y h => fu.same y h.2
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := args
  refine (makerRun (D := depth) (key := key) (sig := sig) (annex := annex) (ext := ext)
    (tools.now fu).maker (by rw [a0, a1, a2]; exact keys.kept same fun _ => id)
    (by rw [a3, a4, a5]; exact sigs.kept same fun _ => id)
    (by rw [a6]; exact check.engine.kept same) check.short (by rw [a0]; exact full) hu.pc
    (by
      rw [hu.stack, hu.thread]
      exact (fu.enter (d := depth) (top := 352) (Nat.le_refl _)
        (by change 352 ≤ 1104; decide)).rebase)
    hu.locals.cached (by omega) (by rw [u1]; decide)
    (by have := hu.locals.effect.grown.room; omega)).bind fun v ⟨back, made, effect⟩ => ?_
  rw [a6, hu.stack] at made
  rw [hu.stack] at effect
  have hv : InOp p H sp g depth I start first (checkSig + 914) (kept q link sig)
      (cost + buildCost H fee) v :=
    ⟨back.1.trans u1, back.2.1.trans hu.stack, back.2.2.trans hu.thread,
      (hu.locals.forget (l' := kept q link sig) (by simp)).step (os := [])
        (rs := [(8, 344)]) effect (fun _ no => by cases no) (of_decide_eq_true rfl) (by decide)
        (by change ∀ r ∈ [(8, 344)], r.1 + r.2 ≤ 1104; decide)⟩
  have fv := hv.locals.frame
  have judged {y z : State} {bit : Bool} {more : Nat}
      (hy : InOp p H sp g depth I start first dispatch (kept q link sig) (cost + buildCost H fee) y)
      (y1 : y.regs 1 = checkSig + 2048) (back : Back y z)
      (at_ : z.regs 10 &&& 0xff = if bit then 1 else 0)
      (effect : GoEffect p writerAssert H (y.regs 2) [(y.regs 2 + 8, 8)] more y.mem z.mem)
      (le : more ≤ scriptCost H fee ext annex) :
      Served p lib (Answered p H sp g depth I start first q link sig
        (if bit then some true else none)
        (cost + (buildCost H fee + scriptCost H fee ext annex + H.charge 24))) z := by
    rw [hy.stack] at effect
    have hz : InOp p H sp g depth I start first (checkSig + 2048) (kept q link sig)
        (cost + buildCost H fee + more) z :=
      ⟨back.1.trans y1, back.2.1.trans hy.stack, back.2.2.trans hy.thread,
        hy.locals.step (os := []) (rs := [(8, 8)]) effect (fun _ no => by cases no)
          (of_decide_eq_true rfl) (by decide)
          (by change ∀ r ∈ [(8, 8)], r.1 + r.2 ≤ 1104; decide)⟩
    exact (settle tools hz at_ check.select line short signed even (by omega) (by omega)).mono
      fun _ done => done.weaken (by omega)
  unfold Made at made
  by_cases size : key.length = 32
  · rw [ite_eq_left size] at made
    unfold accepts
    cases result : parsed key sig with
    | none =>
      rw [result] at made
      rw [ite_eq_left ⟨size, by simp⟩]
      refine (copyRun code hv).bind fun w ⟨hw, w10, _⟩ => ?_
      rw [ite_eq_right made] at hw
      have joined := hv.locals.step (os := []) (rs := copies) hw.locals.effect
        (fun _ no => by cases no) (of_decide_eq_true rfl) (by decide)
        (by change ∀ r ∈ copies, r.1 + r.2 ≤ 1104; decide)
      refine RV64.Served.block (giveUp code hw (w10.trans_ne made) even) fun y ⟨failed, ym⟩ =>
        .done ⟨failed, ?_⟩
      rw [ym]
      exact joined.weaken (by omega)
    | some found =>
      obtain ⟨kind, body⟩ := found
      rw [result] at made
      obtain ⟨fine, o, own, free, record⟩ := made
      refine (passRun code hv fine).bind fun y ⟨hy, y1, y10, moves, words⟩ => ?_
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
      have lent : GoFrame p H ⟨sp, depth, 16⟩ g (Among I [(sp + word 432, 288), (o, 160)]) y.mem
          y.mem :=
        (fy.enter (d := depth) (top := 16) (Nat.le_refl _) (by change 16 ≤ 1104; decide)).sources
          fun r mem => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
            rcases mem with rfl | rfl
            · exact .slot fy (Nat.le_refl _) (by decide) (by change 432 + 288 ≤ 1104; decide)
            exact (Source.owned (own.after moves.grown)).enter fy (Nat.le_refl _)
              (by change 16 ≤ 1104; decide)
      obtain ⟨tag, leaf, copy⟩ := record.copy (b := sp + word 432)
        (Q := fun a => p.readable a ∧ Among I [(sp + word 432, 288), (o, 160)] a) still
        (fun a h => ⟨h.1, h.2.imp_right fun ⟨r, mem, near⟩ => ⟨r, .tail _ mem, near⟩⟩)
        (Among.span (r := (sp + word 432, 288))
          (fy.held.high fy.held.read (by change 432 + 288 ≤ 1104; decide)) (.head _))
        (by
          have := fy.aligned
          dsimp only at this
          rw [BitVec.toNat_add]
          change (sp.toNat + 432) % 2 ^ 64 % 8 = 0
          omega)
        fun i small => by
          have := words i small
          rwa [word, word, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc,
            ← BitVec.add_assoc] at this
      refine (dispatchRun (I := Among I [(sp + word 432, 288), (o, 160)]) (D := depth) (e := e)
        (fee := fee) (most := most) (i := ctx.index)
        (outs := ctx.spentOutputs) (tx := ctx.tx) (hashKind := kind) (key := key) (sig := body)
        (annex := annex) (ext := ext) (v := engineArgs start q.vm kind) (tools.widen fy).method
        (by
          rw [y10]
          exact ⟨by have := leaf.1.1; omega, fun i hi => leaf.1.2 i (by omega)⟩)
        (by rw [y10]; exact tag) (by rw [y10]; exact leaf) (by rw [y10]; exact copy)
        (given.kept fy.same fun _ => .inl)
        (check.body.trans (given.tx.body fun a mem => fy.same a mem.2).symm) check.long
        ⟨check.short.1, by
          obtain ⟨rfl, -⟩ := parsed_body result
          rw [List.length_take]
          have := check.short.2
          omega⟩ hy.pc (by rw [hy.stack, hy.thread]; exact lent) hy.locals.cached deep
        (by rw [y1]; decide) (by have := hy.locals.effect.grown.room; omega)).bind
        fun z ⟨back, bit, effect⟩ => ?_
      refine (judged hy y1 back bit effect (Nat.le_refl _)).mono fun _ done => ?_
      have rule (b : Bool) : (if b then some true else none) =
          if key.length = 32 ∧ ¬b then none else some true := by cases b <;> simp [size]
      exact rule _ ▸ done
  rw [ite_eq_right size] at made
  rw [ite_eq_right fun no => size no.1]
  refine (passRun code hv made.1).bind fun y ⟨hy, y1, y10, moves, words⟩ => ?_
  have fy := hy.locals.frame
  have lent : GoFrame p H ⟨sp, depth, 16⟩ g (Among I [(sp + word 432, 288)]) y.mem y.mem :=
    (fy.enter (d := depth) (top := 16) (Nat.le_refl _) (by change 16 ≤ 1104; decide)).sources
      fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact .slot fy (Nat.le_refl _) (by decide) (by change 432 + 288 ≤ 1104; decide)
  have span := Among.span (I := I) (os := [(sp + word 432, 288)]) (r := (sp + word 432, 288))
    (fy.held.high fy.held.read (by change 432 + 288 ≤ 1104; decide)) (.head _)
  have tag : readLE y.mem (sp + word 432) 1 = 4 :=
    (same_byte (words 0 (by decide))).trans made.2
  refine (unknownRun (I := Among I [(sp + word 432, 288)]) (D := depth) (tools.widen fy).method.text
    (by
      rw [y10]
      exact ⟨by have := span.1; omega, fun i hi => span.2 i (by omega)⟩)
    (by rw [y10]; exact tag) hy.pc (by rw [hy.stack, hy.thread]; exact lent) hy.locals.cached
    (by omega) (by rw [y1]; decide)).bind fun z ⟨back, bit, effect⟩ => ?_
  exact judged (bit := true) hy y1 back bit effect (Nat.zero_le _)

end BtcLean.Impl.ISA.RV64.OpTapscript
