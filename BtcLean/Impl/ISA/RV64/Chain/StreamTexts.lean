import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.RV64.Chain.StreamTexts.Messaging

/-!
  # A message from a string stream in Core on RV64

  Checked claims:
  * `Texts.create`, `Messaging.print`, `Messaging.text`, `Messaging.destroy`: the calls that
    print a message on the stack of the caller. The strings of the reject path stay.
  * `Messaging.stores`: the caller may write to its stack between the calls.
  * `FreshState.past`: the state has no verdict while the message is printed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M : StreamModel p}
  {m1 m heap : Memory} {w : Nat → Word} {sp a d : Word} {c k : Nat} {R T bs : List (Word × Nat)}
  {ts : List Text}

/-- Two blocks in use at different times have different addresses. -/
private theorem block_ne {q g : Word × Nat} (new : Unused H m g) (live : 0 < q.2)
    (own : H.Owned m q.1 q.2) (some : 0 < g.2) : q.1 ≠ g.1 := fun eq => by
  refine new q.1 ?_ ?_
  · rw [Hits, eq, BitVec.sub_self]
    exact some
  · have := own 0 live
    rwa [Tokenizer.word, BitVec.add_zero] at this

/-- A step that leaves the stream and the strings alone. -/
theorem Messaging.quiet (h : Messaging p H M R c a bs ts m1 m) (step : Since H [] T k m heap)
    (same : Frozen p m heap) (inside : ∀ q ∈ T, ∃ r ∈ R, Part q r)
    (gap : ∀ t ∈ ts, ∀ q ∈ T, Apart q (t.at_, 32)) (off : ∀ q ∈ T, Apart q (a, 376))
    (taken : ∀ q ∈ T, H.Owned m1 q.1 q.2) : Messaging p H M R (c + k) a bs ts m1 heap := by
  obtain ⟨texts, ⟨object, own, live, apart, state⟩, new, others⟩ := h
  refine ⟨texts.quiet step inside gap, ⟨object, step.owned own, fun q mem => ?_, apart,
    M.moved state same (step.copy own off) fun q mem => ?_⟩, new, others⟩
  · obtain ⟨some, nonzero, block⟩ := live q mem
    exact ⟨some, nonzero, step.blocks _ _ some nonzero block (by simp)⟩
  · exact step.copy (H.inside _ _ _ (live q mem).2.2) fun s mem' =>
      ((new q mem).apart (taken s mem')).symm

/-- The caller writes to its stack. -/
theorem Messaging.stores (h : Messaging p H M R c a bs ts m1 m) (stores : Changes T m heap)
    (same : Frozen p m heap) (inside : ∀ q ∈ T, ∃ r ∈ R, Part q r)
    (gap : ∀ t ∈ ts, ∀ q ∈ T, Apart q (t.at_, 32)) (off : ∀ q ∈ T, Apart q (a, 376))
    (taken : ∀ q ∈ T, H.Owned m1 q.1 q.2) : Messaging p H M R c a bs ts m1 heap :=
  h.quiet (k := 0) (.changes stores fun q mem => h.texts.step.owned (taken q mem)) same inside gap
    off taken

/-- The constructor of the stream. -/
theorem Texts.create (h : Texts p H R c ts m1 m) (cover : lib.Covers (streamLibrary H M))
    (stack : Owned p.readable p.writable 16 (sp - 16384#64, 16384))
    (stackTaken : H.Owned m1 (sp - 16384#64) 16384)
    (stackIn : ∃ r ∈ R, Part (sp - 16384#64, 16384) r)
    (own : Owned p.readable p.writable 8 (a, 376)) (taken : H.Owned m1 a 376)
    (inside : ∃ r ∈ R, Part (a, 376) r) (gap : Apart (sp - 16384#64, 16384) (a, 376))
    (off : ∀ t ∈ ts, Apart (a, 376) (t.at_, 32) ∧ Apart (sp - 16384#64, 16384) (t.at_, 32))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = a) :
    Leads p lib ⟨StreamCall.create.base, w, m⟩ (Handed H ⟨StreamCall.create.base, w, m⟩
      [(a, 376), (sp - 16384#64, 16384)] fun _ heap =>
        Since H [] [(a, 376), (sp - 16384#64, 16384)] 0 m heap ∧
        Messaging p H M R c a [] ts m1 heap) := by
  have args : StreamCall.create.Arguments p H M w m := by
    simp only [StreamCall.Arguments, streamStack, w2, w10]
    exact ⟨own, h.step.owned taken, gap⟩
  refine (leads_stream .create cover w1 (by rwa [streamStack, w2])
    (by rw [w2]; exact h.step.owned stackTaken) args).mono ?_
  rintro t ⟨back, step, stream⟩
  rw [streamStack, w2, w10] at step
  rw [w10] at stream
  refine ⟨back, step.keeps, step, h.quiet (d := 0) step ?_ ?_, stream, by simp, by simp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => off u mem

/-- The call that prints the message into the new stream. -/
theorem Messaging.print (h : Messaging p H M R c a [] ts m1 m)
    (cover : lib.Covers (streamLibrary H M))
    (stack : Owned p.readable p.writable 16 (sp - 16384#64, 16384))
    (stackTaken : H.Owned m1 (sp - 16384#64) 16384)
    (stackIn : ∃ r ∈ R, Part (sp - 16384#64, 16384) r) (inside : ∃ r ∈ R, Part (a, 376) r)
    (gap : Apart (sp - 16384#64, 16384) (a, 376))
    (off : ∀ t ∈ ts, Apart (a, 376) (t.at_, 32) ∧ Apart (sp - 16384#64, 16384) (t.at_, 32))
    (texts : Constant p coreRV64ContextTextsBase coreRV64ContextTexts m)
    (list : Shown p.readable 8 (d, 24)) (name : readLE m d 8 = 0x93bbc8#64)
    (one : readLE m (d + 8#64) 8 = 0x12d25c#64) (two : readLE m (d + 16#64) 8 = 0x6240e#64)
    (room : ∃ j, H.room m (j + 4)) (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = a)
    (w11 : w 11 = 0x93bbe0#64) (w12 : w 12 = d) (w13 : w 13 = 1#64) :
    Leads p lib ⟨StreamCall.print.base, w, m⟩ (Handed H ⟨StreamCall.print.base, w, m⟩
      [(a, 376), (sp - 16384#64, 16384)] fun _ heap =>
        Since H [] [(a, 376), (sp - 16384#64, 16384)] 4 m heap ∧
        ∃ bs, Messaging p H M R (c + 4) a bs ts m1 heap) := by
  have args : StreamCall.print.Arguments p H M w m := by
    simp only [StreamCall.Arguments, streamStack, w2, w10, w11, w12, w13]
    exact ⟨h.stream, gap, ⟨trivial, texts⟩, ⟨list, name, one, two⟩, trivial, room⟩
  refine (leads_stream .print cover w1 (by rwa [streamStack, w2])
    (by rw [w2]; exact h.texts.step.owned stackTaken) args).mono ?_
  rintro t ⟨back, step, bs, stream, new⟩
  rw [streamStack, w2, w10] at step
  rw [w10] at stream
  refine ⟨back, step.keeps, step, bs, h.texts.quiet step ?_ ?_, stream,
    fun q mem => (new q mem).since h.texts.step, fun u mem q block g gone => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => off u mem
  · have used := (h.texts.live u mem).used q block
    exact block_ne (new g gone) used.1 used.2 (stream.live g gone).1

/-- The text of the stream becomes a string at `d`. -/
theorem Messaging.text (h : Messaging p H M R c a bs ts m1 m)
    (cover : lib.Covers (streamLibrary H M))
    (stack : Owned p.readable p.writable 16 (sp - 16384#64, 16384))
    (stackTaken : H.Owned m1 (sp - 16384#64) 16384)
    (stackIn : ∃ r ∈ R, Part (sp - 16384#64, 16384) r)
    (own : Owned p.readable p.writable 8 (d, 32)) (taken : H.Owned m1 d 32)
    (inside : ∃ r ∈ R, Part (d, 32) r) (gap : Apart (sp - 16384#64, 16384) (d, 32))
    (away : Apart (d, 32) (a, 376)) (gap' : Apart (sp - 16384#64, 16384) (a, 376))
    (off : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (sp - 16384#64, 16384) (t.at_, 32))
    (room : ∃ j, H.room m (j + 4)) (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = d)
    (w11 : w 11 = a + 8#64) (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem) :
    Leads p lib ⟨StreamCall.text.base, w, m⟩ (Handed H ⟨StreamCall.text.base, w, m⟩
      [(d, 32), (sp - 16384#64, 16384)] fun _ heap =>
        Since H [] [(d, 32), (sp - 16384#64, 16384)] 4 m heap ∧
        ∃ t : Text, t.at_ = d ∧ t.size + 1 ≤ 57344 ∧
          Messaging p H M R (c + 4) a bs (t :: ts) m1 heap) := by
  have args : StreamCall.text.Arguments p H M w m := by
    simp only [StreamCall.Arguments, streamStack, w2, w10, w11]
    exact ⟨⟨a, bs, rfl, h.stream, gap', away⟩, own, h.texts.step.owned taken, gap, room⟩
  refine ((leads_stream .text cover w1 (by rwa [streamStack, w2])
    (by rw [w2]; exact h.texts.step.owned stackTaken) args).frozen keep).mono ?_
  rintro t ⟨⟨back, step, n, cs, small, string, new⟩, same⟩
  rw [streamStack, w2, w10] at step
  rw [w10] at string
  have both : ∀ q ∈ [(d, 32), (sp - 16384#64, 16384)], ∃ r ∈ R, Part q r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨inside, stackIn⟩
  have offs : ∀ t ∈ ts, ∀ q ∈ [(d, 32), (sp - 16384#64, 16384)], Apart q (t.at_, 32) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun u mem => off u mem
  have next := h.quiet step same both offs (by simpa using ⟨away, gap'⟩)
    (by simpa using ⟨taken, stackTaken⟩)
  refine ⟨back, step.keeps, step, ⟨d, n, cs⟩, rfl, small,
    h.texts.push step both offs string new taken fun u mem => (off u mem).1, next.stream, h.new,
    List.forall_mem_cons.mpr ⟨fun q block g gone eq => ?_, h.others⟩⟩
  have mine := h.stream.live g gone
  exact block_ne (new q block) mine.1 (H.inside _ _ _ mine.2.2) (string.used q block).1 eq.symm

/-- The destructor returns the blocks of the stream. -/
theorem Messaging.destroy (h : Messaging p H M R c a bs ts m1 m)
    (cover : lib.Covers (streamLibrary H M))
    (stack : Owned p.readable p.writable 16 (sp - 16384#64, 16384))
    (stackTaken : H.Owned m1 (sp - 16384#64) 16384)
    (stackIn : ∃ r ∈ R, Part (sp - 16384#64, 16384) r) (inside : ∃ r ∈ R, Part (a, 376) r)
    (gap : Apart (sp - 16384#64, 16384) (a, 376))
    (off : ∀ t ∈ ts, Apart (a, 376) (t.at_, 32) ∧ Apart (sp - 16384#64, 16384) (t.at_, 32))
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = sp) (w10 : w 10 = a) :
    Leads p lib ⟨StreamCall.destroy.base, w, m⟩ (Handed H ⟨StreamCall.destroy.base, w, m⟩
      (bs ++ [(a, 376), (sp - 16384#64, 16384)]) fun _ heap =>
        Since H bs [(a, 376), (sp - 16384#64, 16384)] 0 m heap ∧ Texts p H R c ts m1 heap) := by
  have args : StreamCall.destroy.Arguments p H M w m := by
    simp only [StreamCall.Arguments, streamStack, w2, w10]
    exact ⟨⟨bs, h.stream⟩, gap⟩
  refine (leads_stream .destroy cover w1 (by rwa [streamStack, w2])
    (by rw [w2]; exact h.texts.step.owned stackTaken) args).mono ?_
  rintro t ⟨back, step⟩
  have step := step bs (by rw [w10]; exact h.stream)
  rw [streamStack, w2, w10] at step
  have texts := h.texts
  refine ⟨back, step.keeps, step, texts.step.trans (d := 0) step
    (fun q mem => ⟨(h.stream.live q mem).1, h.new q mem⟩) fun q mem => .inl ?_, fun u mem => ?_,
    texts.new, texts.slot, texts.apart⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact inside
    · exact stackIn
  · exact (texts.live u mem).past step (texts.step.owned (texts.slot u mem))
      (by simpa using off u mem) (fun g gone => (h.new g gone).apart (texts.slot u mem))
      (h.others u mem)

/-- A fresh state survives the return of other blocks. -/
theorem FreshState.past {gone : List (Word × Nat)} (h : FreshState p H a m)
    (step : Since H gone T c m heap) (gap : ∀ q ∈ T, Apart q (a, 72))
    (away : ∀ g ∈ gone, Apart g (a, 72)) : FreshState p H a heap := by
  obtain ⟨object, taken, mode, reason, message⟩ := h
  have off : ∀ q ∈ gone ++ T, Apart q (a, 72) := fun q mem =>
    (List.mem_append.mp mem).elim (away q) (gap q)
  have copy : Copy m heap a a 72 := fun _ lt =>
    step.keeps.byte taken (fun q mem => (off q mem).reads) lt
  refine ⟨object, fun i lt => step.used _ (taken i lt) (outside_iff.mpr fun g mem hit => ?_),
    by rv_fact, by rv_fact, by rv_fact⟩
  refine away g mem _ hit ?_
  rw [Hits, Tokenizer.word]
  rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by ring, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.Chain
