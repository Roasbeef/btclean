import BtcLean.Impl.ISA.RV64.LeafHash
import BtcLean.Impl.ISA.TreeCost

/-!
  # The leaf hash of btcd on RV64

  This module joins the blocks of tapLeafHash with the calls between them.

  Checked claims:
  * The function writes the BIP341 leaf hash of the version and the script to
    the result area of its caller.
  * It changes only its result area, its spill slots, the unused stack and
    free heap memory.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The return of a function that writes a hash of 32 bytes to the result area
eight bytes above the stack pointer. The function may also change its spill
slots, so that `n` bytes change in all. -/
def Hashed (p : Permissions) (H : GoHeap) (n : Nat) (hash : List UInt8) (cost : Nat)
    (s t : State) : Prop :=
  Back s t ∧ ShaReply.argument t.mem (s.regs 2 + 8) 32 = hash ∧
    GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, n)] cost s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link kind src len cap o d : Word}
  {D depth e fee cost size most : Nat} {I : Word → Prop} {start : Memory} {s : State} {l : Fields}
  {post : State → Prop} {msg code : List UInt8} {v : UInt8}

/-- After the tagged hash the function copies the hash twice and returns. -/
theorem leafFinish (tools : Linked p I start (leaf, btcdRV64TapLeafHash))
    (h : InLeaf p H sp g depth I start start (leaf + 230) [(0, 8, link)] cost s)
    (even : link &&& ~~~1 = link) (own : GoOwned p H ⟨sp, depth, 192⟩ I (s.regs 10) 32 s.mem) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 120 ∧ t.regs 27 = g ∧
      ShaReply.argument t.mem (sp + 128) 32 = ShaReply.argument s.mem (s.regs 10) 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 192⟩ g I start start leafArea [] cost t.mem := by
  refine (leafReply tools h rfl).next fun t ⟨ht, t10, t7, t6, tm⟩ => ?_
  refine (ht.copied (tools.part 238 (by decide) (by decide) (by decide +kernel)) ByteLoop.roundReply
    t10
    t7 t6 own.read (own.frame (off := 56) (l := 32) h.locals.frame
      (by change 56 + 32 ≤ 192; decide)) (of_decide_eq_true rfl) (by decide)
    (by decide)).next fun u ⟨hu, _⟩ => ?_
  refine (leafResult tools hu).next fun v ⟨hv, v8, v7, v6, vm⟩ => ?_
  refine (hv.moved (tools.part 320 (by decide) (by decide) (by decide +kernel)) ByteLoop.roundLocal
    v8 v7
    v6 (.inr (by decide)) (by decide) (of_decide_eq_true rfl) (by decide) (by decide)).next
    fun w ⟨hw, same, _⟩ => ?_
  refine (leafLeave tools hw (by simp) even).next fun x ⟨pc, x2, x27, xm⟩ =>
    ⟨x, .refl, pc, x2, x27, ?_, ?_⟩
  · rw [xm]
    refine same.trans (argument_words fun i hi => ?_)
    refine (quad_words (fun f mem => hv.locals.holds f (List.mem_append_left _ mem)) i hi).trans ?_
    rw [tm]
  rw [xm]
  exact hw.locals.forget (List.forall_mem_nil _)

/-- The function writes the leaf hash to the result area. -/
theorem leafRun (tools : TreeTools p lib H I s.mem e fee most) (pc : s.pc = leaf)
    (frame : GoFrame p H ⟨s.regs 2, D, 72⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 8 ≤ e ∧ e + 120 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (kind : UInt8.ofBitVec ((s.regs 10).truncate 8) = v)
    (script : SliceArg p H ⟨s.regs 2, D, 72⟩ s.mem (s.regs 11) (s.regs 12) (s.regs 13) code)
    (short : (Script.Sighash.serializeScriptCode code).length + 1 ≤ most)
    (room : leafCost H fee ≤ H.room s.mem) :
    Served p lib (Hashed p H 64 (Script.Taproot.tapLeafHash v code) (leafCost H fee) s) s := by
  -- The script becomes an input of the function.
  have wide : GoFrame p H ⟨s.regs 2, D, 72⟩ (s.regs 27) (Among I [(s.regs 11, code.length)]) s.mem
      s.mem := frame.sources fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact script.source
  have tools : TreeTools p lib H (Among I [(s.regs 11, code.length)]) s.mem e fee most :=
    tools.widen frame
  have data := Among.span (I := I) (os := [(s.regs 11, code.length)])
    (r := (s.regs 11, code.length)) script.source.1 (.head _)
  generalize Among I [(s.regs 11, code.length)] = J at *
  unfold leafCost at room ⊢
  have text := tools.texts (leaf, btcdRV64TapLeafHash) (by simp [treeTexts])
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 72⟩ (s.regs 27) J s.mem s.mem [(8, 64)] [] 0
      s.mem := ⟨wide, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  refine .block (leafEnter text base (by omega) pc rfl rfl rfl rfl) fun t ⟨ht, t5, t6⟩ => ?_
  refine .block (ht.wiped (text.part 64 (by decide) (by decide) (by decide +kernel)) t5 t6
    (of_decide_eq_true rfl) (by decide) (by decide)) fun t ⟨ht, _⟩ => ?_
  refine .block (leafObject text ht) fun t ⟨ht, t1, t10⟩ => ?_
  refine ht.make tools.base.texts .buffer (tools.base.types .buffer) tools.base.makes (by omega)
    t1 (by decide) t10 (of_decide_eq_true rfl) (by change 0 + H.charge 40 ≤ _; omega)
    (fun t o t10 aligned own _ zero _ ht => ?_) (by decide) (by decide)
  have stage : OnLeaf p H (s.regs 2 - word 120) (s.regs 27) (D - 120) J s.mem o _ _ _ 0 [] t :=
    ⟨ht.pc, ht.stack, ht.thread, ⟨ht.locals, 0, 0, .empty own (aligned (by decide)) zero⟩,
      Nat.le_refl _⟩
  refine .block (leafKind text stage t10) fun t ⟨ht, t1, t10, t11⟩ => ?_
  -- The leaf version.
  refine ht.hop (hopByte tools.base.texts) fun u hu regs um => ?_
  obtain ⟨ptr, cap, buffer⟩ := hu.seat.buffer
  have u10 := (regs 10 (by decide)).trans t10
  have u11 := (regs 11 (by decide)).trans t11
  have u1 := (regs 1 (by decide)).trans t1
  refine (tools.base.buffer.byte J s.mem ptr cap [] u (fun _ => id) (fun _ _ => rfl)
    (hu.enter (high := 24) (tools.base.texts _ (by simp [texts])) (by omega) (by decide) u1
      (by decide)) ?_ (by rw [List.length_nil]; omega) (hu.room (fee := fee)
        (by change 0 + H.charge 40 + fee ≤ _; omega))).bind fun t ⟨ret, _, reply, effect⟩ => ?_
  · rw [u10, hu.stack]
    exact (buffer.enter hu.seat.locals.frame (by dsimp only; omega) (by dsimp only; decide)).held
  rw [u10] at reply effect
  have ht := hu.back buffer ret u1 reply effect (of_decide_eq_true rfl) (by decide) (by decide)
    (Nat.le_refl _)
  have byte : UInt8.ofBitVec ((u.regs 11).truncate 8) = v := by
    rw [u11, ← kind]
    refine congrArg UInt8.ofBitVec ?_
    generalize s.regs 10 = x
    bv_decide
  rw [byte] at ht
  -- The script with its length.
  refine Served.block (leafScript text ht) fun t ⟨ht, t1, t10, t11, t12, t13, t14, t15⟩ => ?_
  obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
  have frame := ht.seat.locals.frame
  have length := script.length
  have source : Source p H ⟨s.regs 2 - word 120, D - 120, 192⟩ t.mem (s.regs 11) code.length :=
    .input frame (data.mono fun _ h => h.1) (data.mono fun _ h => h.2)
  refine (tools.base.writers.script J s.mem ptr cap [v] code t (fun _ => id) (fun _ _ => rfl)
    (ht.enter (high := 56)
    (tools.texts (btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes) (by simp [treeTexts]))
    (by omega) (by decide) t1 (by decide)) t10
    ((tools.base.constants (btcdRV64WriterITabBase, btcdRV64WriterITab)
      (by simp [constants])).now frame) ?_ ?_ t12 (t14.trans script.size)
    (by rw [t15]; exact script.room) ?_ ?_ ?_ (ht.room (fee := fee)
      (by change 0 + H.charge 40 + fee + fee ≤ _; omega))).bind fun u ⟨ret, _, reply, effect⟩ => ?_
  · rw [t11, ht.stack]
    exact (buffer.enter frame (by dsimp only; omega) (by dsimp only; decide)).held
  · rw [List.length_singleton]
    omega
  · rw [t13, ht.stack]
    exact source.enter frame (by dsimp only; omega) (by dsimp only; decide)
  · rw [t11, t13]
    exact fun r mem i hi => (buffer.fresh r mem).1.apart _ (data.2 i hi).2
  · rw [t13, t14]
    exact (frame.argument (by rw [length]; exact data.mono fun _ h => h.2)).trans script.bytes
  rw [t11] at reply effect
  have hu := ht.back buffer ret t1 reply effect (of_decide_eq_true rfl) (by decide) (by decide)
    (Nat.le_refl _)
  -- The tagged hash.
  obtain ⟨N, digest⟩ : ∃ N, N = [v] ++ Script.Sighash.serializeScriptCode code := ⟨_, rfl⟩
  have size : N.length ≤ most := by
    rw [digest, List.length_append, List.length_singleton]
    omega
  rw [List.nil_append, ← digest] at hu
  obtain ⟨ptr, cap, buffer⟩ := hu.seat.buffer
  have hu := hu.relax (l' := [(88, 8, o), (0, 8, s.regs 1)]) (by simp) (Nat.le_refl _)
    (Nat.le_refl _)
  refine Served.block (leafMessage text (tools.tags .leaf).1 hu buffer)
    fun t ⟨ht, buffer, t1, t10, t11, t12, t13, t14, _⟩ => ?_
  have frame := ht.seat.locals.frame
  have stack := ht.stack
  have a0 : readLE t.mem (s.regs 2 - word 120 + 96) 8 = ptr := ht.know (96, 8, _) (by simp)
  have a1 : readLE t.mem (s.regs 2 - word 120 + 96 + 8) 8 = word N.length := by
    rw [BitVec.add_assoc]
    exact ht.know (104, 8, _) (.tail _ (.tail _ (.head _)))
  have a2 : readLE t.mem (s.regs 2 - word 120 + 96 + 16) 8 = cap := by
    rw [BitVec.add_assoc]
    exact ht.know (112, 8, _) (by simp)
  have fits := buffer.holds.fits
  refine Served.bind (tools.base.tagged J s.mem Taproot.TapTag.leaf.name N t (fun _ => id)
    (fun _ _ => rfl) (ht.enter (high := 56)
      (tools.base.texts (btcdRV64TaggedHashBase, btcdRV64TaggedHash) (by simp [texts])) (by omega)
      (by decide) t1 (by decide)) (.of_text (tools.tags .leaf).2 (TapTag.texts_eq .leaf).1 rfl
        (by decide) t10 ⟨t11, t12⟩ t14
        ⟨by rw [t13]; exact (ht.get (q := 96) (k := 8) (by decide)).1, by
          rw [t13, a2]
          exact buffer.holds.small.trans (by decide)⟩
        ⟨?_, by rw [t13]; exact a1, by rw [t13, a2]; exact fits, ?_,
          by rw [t13, a0]; exact buffer.holds.bytes⟩) size
    (ht.room (fee := fee) (by change 0 + H.charge 40 + fee + fee + fee ≤ _; omega)))
    fun u ⟨ret, new, hash, effect⟩ => ?_
  · rw [stack, t13]
    exact .slot frame (by dsimp only; omega) (by decide) (by decide : 96 + 24 ≤ 192)
  · rw [stack, t13, a0]
    have cut {P : Word → Prop} (h : Span P ptr cap.toNat) : Span P ptr N.length :=
      ⟨by have := h.1; omega, fun i hi => h.2 i (by omega)⟩
    exact Source.enter (a := ⟨s.regs 2 - word 120, D - 120, 192⟩)
      ⟨cut buffer.data.read, cut buffer.data.safe, cut buffer.data.off⟩ frame
      (by dsimp only; omega) (by decide : 56 ≤ 192)
  rw [stack] at effect
  have hu : InLeaf p H (s.regs 2 - word 120) (s.regs 27) (D - 120) J s.mem s.mem (leaf + 230)
      [(0, 8, s.regs 1)] _ u :=
    ⟨ret.1.trans t1, ret.2.1.trans stack, ret.2.2.trans ht.thread,
      (ht.seat.locals.step (os := []) (rs := [(8, 48)]) effect (fun _ no => by cases no)
        (of_decide_eq_true rfl) (by decide)
        (by change ∀ r ∈ [(8, 48)], r.1 + r.2 ≤ 192; decide)).forget (by simp)⟩
  refine Served.block (leafFinish text hu even (new.owned frame))
    fun w ⟨wpc, w2, w27, bytes, locals⟩ => .done ⟨⟨wpc, ?_, w27⟩, ?_, ?_⟩
  · exact w2.trans (BitVec.sub_add_cancel _ _)
  · rw [show s.regs 2 + 8 = s.regs 2 - word 120 + 128 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, bytes, hash, digest]
    rfl
  have done := (locals.weaken (more := H.charge 40 + fee + fee + fee)
    (by change 0 + H.charge 40 + fee + fee + fee ≤ _; omega)).higher (k := 120)
    (a := ⟨s.regs 2, D, 72⟩) (area := [(8, 64)]) (l := []) wide (by dsimp only; omega)
  exact done.effect

end BtcLean.Impl.ISA.RV64.Taproot
