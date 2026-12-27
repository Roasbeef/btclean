import BtcLean.Impl.ISA.RV64.BufferRuns
import BtcLean.Impl.ISA.RV64.SegwitNested
import BtcLean.Impl.ISA.RV64.TaprootAnnexReturn
import BtcLean.Impl.ISA.TaprootPicks

/-!
  # The annex option of the btcd BIP341 signature hash on RV64

  The verifiers of the key path and of the script path pass a closure that
  holds the annex. The closure stores the hash of the serialized annex.

  Checked claims:
  * The closure selects the annex and keeps the BIP342 extension.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g c b src : Word}
  {depth e fee most : Nat} {I : Word → Prop} {start : Memory} {script : Bool}
  {annex : List UInt8}

/-- The heap that the option takes. -/
def annexCost (H : GoHeap) (fee : Nat) : Nat := H.charge 40 + fee + fee

/-- The closure stores the hash of the annex that it holds. -/
theorem annexOption (code : Linked p I start (annexed script))
    (texts : ∀ t ∈ texts, Linked p I start t)
    (writer : Linked p I start (btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes))
    (jump : Linked p I start (btcdRV64BufferBytesTrampolineBase, btcdRV64BufferBytesTrampoline))
    (bytes : Linked p I start (btcdRV64BufferBytesBase, btcdRV64BufferBytes))
    (hash : Linked p I start (btcdRV64HashBBase, btcdRV64HashB))
    (table : Constant p I start (btcdRV64WriterITabBase, btcdRV64WriterITab))
    (type : Constant p I start (GoType.buffer.base, GoType.buffer.image))
    (makes : GoType.Makes p lib H e) (writers : BufferRuns p lib H e most fee I start)
    (calls : HashBRuns p lib H e most fee I start) (deep : 8 ≤ e)
    (align : c.toNat % 8 = 0) (span : Span (fun x => p.readable x ∧ I x) c 32)
    (entry : readLE start c 8 = (annexed script).1) (srcAt : readLE start (c + 8) 8 = src)
    (size : readLE start (c + 16) 8 = word annex.length)
    (room : annex.length ≤ (readLE start (c + 24) 8).toNat ∧
      (readLE start (c + 24) 8).toNat < 2 ^ 63)
    (data : Span (fun x => p.readable x ∧ I x) src annex.length)
    (held : ShaReply.argument start src (word annex.length) = annex)
    (short : (Script.Sighash.serializeScriptCode annex).length ≤ most)
    (quiet : Quiet p I start) :
    Choice p lib H (e + 88) (annexCost H fee) I start c fun x => (some annex, x.2) where
  closure := ⟨align, by simpa [word] using (span.field 0 8 (by decide)).mono fun _ h => h.1,
    by simpa [word] using (span.field 0 8 (by decide)).mono fun _ h => h.2⟩
  even := by rw [entry]; cases script <;> decide
  run a first os q x s pc s26 s10 even stack le high frame cached chosen live left := by
    rw [entry] at pc
    obtain ⟨S, D, top⟩ := a
    dsimp only at stack le high
    unfold annexCost at left
    -- The memory at the entry is the reference for the closure.
    have now {t : Word × Array (BitVec 8)} (h : Linked p I start t) : Linked p I s.mem t :=
      ⟨h.1, h.2.1, h.now frame⟩
    have small := (frame.enter (d := D) (top := 24) le_rfl high).rebase
    have base : GoLocals writerAssert p H ⟨S, D, 24⟩ (s.regs 27) I s.mem s.mem [(8, 16)] [] 0
        s.mem :=
      ⟨small, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
    refine .block (annexEnter (now code) base (by omega) pc stack rfl rfl s10 s26 align span)
      fun t ⟨ht, t1, t10⟩ => ?_
    have part (off : Nat) (fits : off + 8 ≤ 32) :
        readLE s.mem (c + word off) 8 = readLE start (c + word off) 8 :=
      frame.read ((span.field off 8 fits).mono fun _ h => h.2)
    rw [show readLE s.mem (c + 8) 8 = src from (part 8 (by decide)).trans srcAt,
      show readLE s.mem (c + 16) 8 = word annex.length from (part 16 (by decide)).trans size,
      show readLE s.mem (c + 24) 8 = readLE start (c + 24) 8 from part 24 (by decide)] at ht
    refine ht.make (fun t mem => now (texts t mem)) .buffer ⟨type.1, type.2.1, type.now frame⟩ makes
      (by omega) t1 (by cases script <;> decide) t10 (of_decide_eq_true rfl)
      (by change 0 + H.charge 40 ≤ _; omega) (fun t o t10 aligned own _ zero _ ht => ?_)
      (by decide) (by decide)
    have stage : StageIn 112 annexArea p H (S - word 88) (s.regs 27) (D - 88) I s.mem o _ _ _ 0 []
        t :=
      ⟨ht.pc, ht.stack, ht.thread, ⟨ht.locals, 0, 0, .empty own (aligned (by decide)) zero⟩,
        Nat.le_refl _⟩
    refine .block (annexWrite stage (now code) t10)
      fun t ⟨ht, t1, t10, t11, t12, t13, t14, t15⟩ => ?_
    have evens : ∀ k ∈ [62, 86, 92, 96], (annexed script).1 + word k &&& ~~~1 =
        (annexed script).1 + word k := by cases script <;> decide
    have frame' := ht.seat.locals.frame
    have wide : (word annex.length).toNat = annex.length := by
      have := (readLE start (c + 24) 8).isLt
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
    have source : Source p H ⟨S - word 88, D - 88, 112⟩ t.mem src annex.length :=
      .input frame' (data.mono fun _ h => h.1) (data.mono fun _ h => h.2)
    refine (writers.script I s.mem ptr cap [] annex t (fun _ => id)
      (fun x mem => frame.same x mem) (ht.enter (high := 56) (now writer)
      (by omega) (by decide) t1 (evens 86 (by simp))) t10
      ((show Constant p I s.mem _ from ⟨table.1, table.2.1, table.now frame⟩).now frame')
      ?_ ?_ t12 t14 (by rw [t15]; exact room) ?_ ?_ ?_ (ht.room (fee := fee)
        (by change 0 + H.charge 40 + fee ≤ _; omega))).bind fun u ⟨ret, _, reply, effect⟩ => ?_
    · rw [t11, ht.stack]
      exact (buffer.enter frame' (by dsimp only; omega) (by decide : 56 ≤ 112)).held
    · rw [List.length_nil, Nat.zero_add]
      exact short
    · rw [t13, ht.stack]
      exact source.enter frame' (by dsimp only; omega) (by decide : 56 ≤ 112)
    · rw [t11, t13]
      exact fun r mem i hi => (buffer.fresh r mem).1.apart _ (data.2 i hi).2
    · rw [t13, t14]
      refine (frame'.argument (by rw [wide]; exact data.mono fun _ h => h.2)).trans ?_
      exact (frame.argument (by rw [wide]; exact data.mono fun _ h => h.2)).trans held
    rw [t11] at reply effect
    have hu := ht.back buffer ret t1 reply effect (of_decide_eq_true rfl) (by decide) (by decide)
      (Nat.le_refl _)
    rw [List.nil_append, Nat.zero_add (Script.Sighash.serializeScriptCode annex).length] at hu
    refine Served.block (annexBytes hu (now code)) fun t ⟨ht, t1, t10⟩ => ?_
    refine .block (ht.bytes (now jump) (now bytes) (by omega) t1 (evens 92 (by simp)) t10)
      fun u ⟨hu, ptr, cap, buffer, u10, u11, u12⟩ => ?_
    refine .block (annexHash hu (now code)) fun t ⟨ht, t1, t10, t11, t12, tm⟩ => ?_
    obtain ⟨N, digest⟩ : ∃ N, N = Script.Sighash.serializeScriptCode annex := ⟨_, rfl⟩
    rw [← digest] at ht buffer u11 short
    rw [← tm] at buffer
    have frame' := ht.seat.locals.frame
    have fits := buffer.holds.fits
    have source : Source p H ⟨S - word 88, D - 88, 112⟩ t.mem ptr N.length := by
      have cut {P : Word → Prop} (h : Span P ptr cap.toNat) : Span P ptr N.length :=
        ⟨by have := h.1; omega, fun i hi => h.2 i (by omega)⟩
      exact ⟨cut buffer.data.read, cut buffer.data.safe, cut buffer.data.off⟩
    refine (calls I s.mem N t (fun _ => id) (fun x mem => frame.same x mem)
      (ht.enter (high := 32) (now hash) (by omega) (by decide) t1 (evens 96 (by simp))) short
      (t11.trans u11) (by rw [t12, u12]; exact fits)
      (by rw [t12, u12]; exact buffer.holds.small.trans (by decide)) ?_ ?_
      (ht.room (fee := fee) (by change 0 + H.charge 40 + fee + fee ≤ _; omega))).bind
      fun u ⟨ret, ⟨read, write, free, live'⟩, u11, u12, made, effect⟩ => ?_
    · rw [t10, u10, ht.stack]
      exact source.enter frame' (by dsimp only; omega) (by decide : 32 ≤ 112)
    · rw [t10, u10, t11, u11]
      exact buffer.holds.bytes
    obtain ⟨d, u10⟩ : ∃ d, u.regs 10 = d := ⟨_, rfl⟩
    rw [u10] at read write free live' made
    have full : d ≠ 0 := New.ne_nil ⟨read, write, free, live'⟩ (by decide)
    rw [ht.stack] at effect
    have locals := ht.seat.locals.step (os := []) (rs := [(8, 24)]) effect (fun _ no => by cases no)
      (of_decide_eq_true rfl) (by decide) (by change ∀ r ∈ [(8, 24)], r.1 + r.2 ≤ 112; decide)
    have hu : ReadyIn 112 annexArea p H (S - word 88) (s.regs 27) (D - 88) I s.mem s.mem
        ((annexed script).1 + 96) _ _ u :=
      ⟨ret.1.trans t1, ret.2.1.trans ht.stack, ret.2.2.trans ht.thread, locals⟩
    have own := (chosen.fresh _ chosen.object).1
    have grown := locals.effect.grown
    have apart : DisjointRead q 64 (S - word 88) 8 := by
      have gap := ((own.deeper (k := 88) frame (by dsimp only; omega)).frame (off := 0) (l := 8)
        (frame.deeper (k := 88) (by dsimp only; omega) rfl)
        (by change 0 + 8 ≤ 88 + top; omega)).flip
      rwa [show (StackArea.deeper ⟨S, D, top⟩ 88).sp + word 0 = S - word 88 from
        BitVec.add_zero _] at gap
    have quiet' : Quiet p I s.mem :=
      ⟨quiet.1, (frame.read (quiet.1.mono fun _ h => h.2)).trans quiet.2⟩
    refine Served.block (annexReturn hu (now code) (by field_mem) (by field_mem) even
      (own.after grown) chosen.holds.aligned apart quiet' u10 u11 u12)
      fun w ⟨wpc, w2, w27, fill⟩ => .done ?_
    have done : GoLocals writerAssert p H ⟨S, D, 24⟩ (s.regs 27) I s.mem s.mem [(8, 16)] [] _
        u.mem := (locals.forget (List.forall_mem_nil _)).higher (k := 88) (a := ⟨S, D, 24⟩)
      (area := [(8, 16)]) (l := []) small (by dsimp only; omega)
    have wider {rs : List (Word × Nat)} {cost : Nat} {m heap : Memory}
        (e : GoEffect p writerAssert H S rs cost m heap)
        (sub : ∀ r ∈ rs, r ∈ touched ⟨S, D, top⟩ q 8) :
        GoEffect p writerAssert H S (touched ⟨S, D, top⟩ q 8) cost m heap :=
      e.mono fun r mem => ⟨r, sub r mem, .refl r⟩
    have e1 := wider done.effect fun r mem => .tail _ mem
    have e2 : GoEffect p writerAssert H S (touched ⟨S, D, top⟩ q 8) 0 u.mem w.mem :=
      (own.after grown).own (.head _) fill.writes
    have old (off k : Nat) (fits : off + k ≤ 64) :
        readLE u.mem (q + word off) k = readLE s.mem (q + word off) k :=
      done.effect.read (own.safe.field off k fits)
        ((own.parts (rs := [(8, 16)]) frame (by simpa using high)).field off k fits)
    have get (f : Nat × Nat × Word) (mem : f ∈ _) := fill.holds f mem
    have unused (i : Nat) (hi : i < 32) : ¬H.live s.mem (d + word i) := fun was =>
      free i hi (ht.seat.locals.effect.grown.live _ was)
    have new : GoOwned p H ⟨S, D, top⟩ I d 32 u.mem := .fresh frame read write unused live'
    have e := e1.trans e2
    have zero : q + word 0 = q := BitVec.add_zero _
    refine ⟨⟨wpc, (w2.trans (BitVec.sub_add_cancel _ _)).trans stack.symm, w27⟩, (d, 32) :: os,
      chosen.annexed (d := d) frame e high live (new.after e2.grown) unused full ?_ ?_
        (get (8, 8, d) (by field_mem)) (get (16, 8, 32) (by field_mem)) ?_ ?_ ?_ ?_, ?_⟩
    · have flag := (get (0, 1, _) (by field_mem)).trans (old 0 1 (by decide))
      dsimp only at flag
      rw [zero] at flag
      exact byte_same flag
    · intro off mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact (get (32, 8, _) (by field_mem)).trans (old 32 8 (by decide))
      · exact (get (40, 8, _) (by field_mem)).trans (old 40 8 (by decide))
      exact (get (48, 8, _) (by field_mem)).trans (old 48 8 (by decide))
    · rw [show readLE w.mem (q + 24) 8 = 32 from get (24, 8, 32) (by field_mem)]
      decide
    · refine (fill.writes.argument (len := 32) (.single (own.miss unused).flip)).trans ?_
      rw [made, digest]
      rfl
    · exact byte_same ((get (56, 1, _) (by field_mem)).trans (old 56 1 (by decide)))
    · exact (get (60, 4, _) (by field_mem)).trans (old 60 4 (by decide))
    refine (e.mono fun r mem => ?_).weaken ?_
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, List.mem_append_left _ chosen.object, .refl _⟩
      exact ⟨r, List.mem_append_right _ mem, .refl r⟩
    change _ + 0 ≤ H.charge 40 + fee + fee
    rw [show GoType.buffer.size = 40 from rfl]
    omega

end BtcLean.Impl.ISA.RV64.Taproot
