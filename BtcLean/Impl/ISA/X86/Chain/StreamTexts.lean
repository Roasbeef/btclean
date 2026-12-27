import BtcLean.Impl.ISA.RV64.Chain.StreamTexts
import BtcLean.Impl.ISA.X86.Chain.StreamLibrary

/-!
  # A message from a string stream in Core on x86-64

  The call pushes its return address, so a function may write 16400 bytes below the stack pointer
  of the caller. The theorems speak of the memory `old` before that store.

  Checked claims:
  * `leads_newStream`, `leads_printStream`, `leads_streamText`, `leads_dropStream`: the calls that
    print a message on the stack of the caller. The strings of the reject path stay.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Messaging Since StreamCall StreamModel Text Texts Unused
  changes_frozen taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M : StreamModel (user p)}
  {m1 old m heap : Memory} {w : Nat → Word} {f : Flags} {fs sp a d : Word} {c k : Nat}
  {R T bs : List (Word × Nat)} {ts : List Text}

/-- The stack below a caller that a stream function may use, with its return address. -/
abbrev streamDeep (sp : Word) : Word × Nat := (sp - 16400#64, 16400)

/-- Two blocks in use at different times have different addresses. -/
private theorem block_ne {q g : Word × Nat} (new : Unused H m g) (live : 0 < q.2)
    (own : H.Owned m q.1 q.2) (some : 0 < g.2) : q.1 ≠ g.1 := fun eq => by
  refine new q.1 ?_ ?_
  · rw [Hits, eq, BitVec.sub_self]
    exact some
  · have := own 0 live
    rwa [Tokenizer.word, BitVec.add_zero] at this

/-- Two parts of a list of two ranges. -/
private theorem two_in {x y : Word × Nat} (one : ∃ r ∈ R, Part x r) (two : ∃ r ∈ R, Part y r) :
    ∀ q ∈ [x, y], ∃ r ∈ R, Part q r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨one, two⟩

/-- Two ranges beside the strings. -/
private theorem two_off {x y : Word × Nat}
    (off : ∀ t ∈ ts, Apart x (t.at_, 32) ∧ Apart y (t.at_, 32)) :
    ∀ t ∈ ts, ∀ q ∈ [x, y], Apart q (t.at_, 32) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact fun u mem => off u mem

section
variable (link : Canonical (readLE m (w 4) 8)) (df : Forward w) (w4 : w 4 = sp - 8#64)
  (push : Changes [(sp - 8#64, 8)] old m)
  (stack : Owned (reads p) (writes p) 16 (sp - 16400#64, 16400))
  (stackTaken : H.Owned m1 (sp - 16400#64) 16400) (stackIn : ∃ r ∈ R, Part (streamDeep sp) r)

include push in
/-- The store of the return address. -/
private theorem pushed (taken : H.Owned old (sp - 16400#64) 16400) :
    Since H [] [streamDeep sp] 0 old m := by
  have part : Part (sp - 8#64, 8) (streamDeep sp) := by region
  refine (Since.changes push ?_).parts ?_
  · simpa using taken_part taken part
  · simpa using part

include push stack stackTaken stackIn in
/-- The store of the return address leaves the stream and the strings alone. -/
private theorem pushed_stream (h : Messaging (user p) H M R c a bs ts m1 old)
    (gap : Apart (streamDeep sp) (a, 376)) (off : ∀ t ∈ ts, Apart (streamDeep sp) (t.at_, 32)) :
    Messaging (user p) H M R c a bs ts m1 m := by
  have part : Part (sp - 8#64, 8) (streamDeep sp) := by region
  have own : Owned (reads p) (writes p) 8 (sp - 8#64, 8) := by region
  obtain ⟨r, mem, inside⟩ := stackIn
  exact h.stores push (changes_frozen push (by simpa using own.write))
    (by simpa using ⟨r.1, r.2, mem, part.trans inside⟩)
    (by simpa using fun t mem => (off t mem).mono part) (by simpa using gap.mono part)
    (by simpa using taken_part stackTaken part)

include w4 in
/-- The stack that the function may use. -/
private theorem deep_part : Part (streamStack w) (streamDeep sp) := by
  rw [streamStack, w4]
  region

include link df w4 stack in
/-- A call of one of the functions. -/
private theorem call (k : StreamCall) (cover : lib.Covers (streamLibrary H M))
    (taken : H.Owned m (sp - 16400#64) 16400) (args : StreamArguments p H M w m k) :
    Leads p lib ⟨streamBase k, w, f, m, fs⟩ fun t =>
      CoreSha.Back ⟨streamBase k, w, f, m, fs⟩ t ∧ StreamEffect p H M w m t.mem k := by
  refine leads_stream k cover link df ?_ ?_ (taken_part taken (deep_part w4)) args
  · rw [w4]
    region
  · rw [w4]
    region

include link df w4 push stack stackTaken stackIn

/-- The constructor of the stream. -/
theorem leads_newStream (h : Texts (user p) H R c ts m1 old)
    (cover : lib.Covers (streamLibrary H M))
    (own : Owned (reads p) (writes p) 8 (a, 376)) (taken : H.Owned m1 a 376)
    (inside : ∃ r ∈ R, Part (a, 376) r) (gap : Apart (streamDeep sp) (a, 376))
    (off : ∀ t ∈ ts, Apart (a, 376) (t.at_, 32) ∧ Apart (streamDeep sp) (t.at_, 32))
    (w7 : w 7 = a) :
    Leads p lib ⟨streamBase .create, w, f, m, fs⟩ (Handed H ⟨streamBase .create, w, f, m, fs⟩
      [(a, 376), streamDeep sp] fun _ heap =>
        Since H [] [(a, 376), streamDeep sp] 0 old heap ∧
        Messaging (user p) H M R c a [] ts m1 heap) := by
  have before := pushed push (h.step.owned stackTaken)
  have h := h.quiet before (by simpa using stackIn) (by simpa using fun t mem => (off t mem).2)
  have args : StreamArguments p H M w m .create := by
    simp only [StreamArguments, w7]
    exact ⟨own, h.step.owned taken, gap.mono (deep_part w4)⟩
  refine (call link df w4 stack .create cover (h.step.owned stackTaken) args).mono ?_
  rintro t ⟨back, step, stream⟩
  rw [w7] at step stream
  have step : Since H [] [(a, 376), streamDeep sp] 0 m t.mem := step.parts (by
    simpa using ⟨.inl .refl, .inr (deep_part w4)⟩)
  exact ⟨back, step.keeps, (before.parts (by simpa using .inr .refl)).trans step (by simp)
    (fun q mem => .inl ⟨q, mem, .refl⟩), h.quiet step (two_in inside stackIn) (two_off off),
    stream, by simp, by simp⟩

/-- The call that prints the message into the new stream. -/
theorem leads_printStream (h : Messaging (user p) H M R c a [] ts m1 old)
    (cover : lib.Covers (streamLibrary H M)) (inside : ∃ r ∈ R, Part (a, 376) r)
    (gap : Apart (streamDeep sp) (a, 376))
    (off : ∀ t ∈ ts, Apart (a, 376) (t.at_, 32) ∧ Apart (streamDeep sp) (t.at_, 32))
    (texts : Literals p coreAMD64BodyTextsBase coreAMD64BodyTexts m)
    (list : Shown (reads p) 8 (d, 24)) (name : readLE m d 8 = 0xc17505#64)
    (one : readLE m (d + 8#64) 8 = 0x220720#64) (two : readLE m (d + 16#64) 8 = 0x709ea#64)
    (room : ∃ j, H.room old (j + 4)) (w7 : w 7 = a) (w6 : w 6 = 0xc1751a#64) (w2 : w 2 = d)
    (w1 : w 1 = 1#64) :
    Leads p lib ⟨streamBase .print, w, f, m, fs⟩ (Handed H ⟨streamBase .print, w, f, m, fs⟩
      [(a, 376), streamDeep sp] fun _ heap =>
        Since H [] [(a, 376), streamDeep sp] 4 old heap ∧
        ∃ bs, Messaging (user p) H M R (c + 4) a bs ts m1 heap) := by
  have before := pushed push (h.texts.step.owned stackTaken)
  have h := pushed_stream push stack stackTaken stackIn h gap fun t mem => (off t mem).2
  have args : StreamArguments p H M w m .print := by
    simp only [StreamArguments, w7, w6, w2, w1]
    exact ⟨h.stream, gap.mono (deep_part w4), ⟨trivial, texts⟩, ⟨list, name, one, two⟩, trivial,
      before.left (d := 4) (by simpa using room)⟩
  refine (call link df w4 stack .print cover (h.texts.step.owned stackTaken) args).mono ?_
  rintro t ⟨back, step, bs, stream, new⟩
  rw [w7] at step stream
  have step : Since H [] [(a, 376), streamDeep sp] 4 m t.mem := step.parts (by
    simpa using ⟨.inl .refl, .inr (deep_part w4)⟩)
  refine ⟨back, step.keeps, (before.parts (by simpa using .inr .refl)).trans step (by simp)
    (fun q mem => .inl ⟨q, mem, .refl⟩), bs, h.texts.quiet step (two_in inside stackIn)
    (two_off off), stream, fun q mem => (new q mem).since h.texts.step,
    fun u mem q block g gone => ?_⟩
  have used := (h.texts.live u mem).used q block
  exact block_ne (new g gone) used.1 used.2 (stream.live g gone).1

/-- The text of the stream becomes a string at `d`. -/
theorem leads_streamText (h : Messaging (user p) H M R c a bs ts m1 old)
    (cover : lib.Covers (streamLibrary H M))
    (own : Owned (reads p) (writes p) 8 (d, 32)) (taken : H.Owned m1 d 32)
    (inside : ∃ r ∈ R, Part (d, 32) r) (gap : Apart (streamDeep sp) (d, 32))
    (away : Apart (d, 32) (a, 376)) (gap' : Apart (streamDeep sp) (a, 376))
    (off : ∀ t ∈ ts, Apart (d, 32) (t.at_, 32) ∧ Apart (streamDeep sp) (t.at_, 32))
    (room : ∃ j, H.room old (j + 4)) (w7 : w 7 = d) (w6 : w 6 = a + 8#64)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem) :
    Leads p lib ⟨streamBase .text, w, f, m, fs⟩ (Handed H ⟨streamBase .text, w, f, m, fs⟩
      [(d, 32), streamDeep sp] fun _ heap =>
        Since H [] [(d, 32), streamDeep sp] 4 old heap ∧
        ∃ t : Text, t.at_ = d ∧ t.size + 1 ≤ 57344 ∧
          Messaging (user p) H M R (c + 4) a bs (t :: ts) m1 heap) := by
  have before := pushed push (h.texts.step.owned stackTaken)
  have h := pushed_stream push stack stackTaken stackIn h gap' fun t mem => (off t mem).2
  have args : StreamArguments p H M w m .text := by
    simp only [StreamArguments, w7, w6]
    exact ⟨⟨a, bs, rfl, h.stream, gap'.mono (deep_part w4), away⟩, own,
      h.texts.step.owned taken, gap.mono (deep_part w4), before.left (d := 4) (by simpa using room)⟩
  refine ((call link df w4 stack .text cover (h.texts.step.owned stackTaken) args).frozen
    keep).mono ?_
  rintro t ⟨⟨back, step, n, cs, small, string, new⟩, same⟩
  rw [w7] at step string
  have step : Since H [] [(d, 32), streamDeep sp] 4 m t.mem := step.parts (by
    simpa using ⟨.inl .refl, .inr (deep_part w4)⟩)
  have next := h.quiet step same (two_in inside stackIn) (two_off off)
    (by simpa using ⟨away, gap'⟩) (by simpa using ⟨taken, stackTaken⟩)
  refine ⟨back, step.keeps, (before.parts (by simpa using .inr .refl)).trans step (by simp)
    (fun q mem => .inl ⟨q, mem, .refl⟩), ⟨d, n, cs⟩, rfl, small,
    h.texts.push step (two_in inside stackIn) (two_off off) string new taken
      fun u mem => (off u mem).1, next.stream, h.new,
    List.forall_mem_cons.mpr ⟨fun q block g gone eq => ?_, h.others⟩⟩
  have mine := h.stream.live g gone
  exact block_ne (new q block) mine.1 (H.inside _ _ _ mine.2.2) (string.used q block).1 eq.symm

/-- The destructor returns the blocks of the stream. -/
theorem leads_dropStream (h : Messaging (user p) H M R c a bs ts m1 old)
    (cover : lib.Covers (streamLibrary H M)) (inside : ∃ r ∈ R, Part (a, 376) r)
    (gap : Apart (streamDeep sp) (a, 376))
    (off : ∀ t ∈ ts, Apart (a, 376) (t.at_, 32) ∧ Apart (streamDeep sp) (t.at_, 32))
    (w7 : w 7 = a) :
    Leads p lib ⟨streamBase .destroy, w, f, m, fs⟩ (Handed H ⟨streamBase .destroy, w, f, m, fs⟩
      (bs ++ [(a, 376), streamDeep sp]) fun _ heap =>
        Since H bs [(a, 376), streamDeep sp] 0 old heap ∧
        Texts (user p) H R c ts m1 heap) := by
  have before := pushed push (h.texts.step.owned stackTaken)
  have h := pushed_stream push stack stackTaken stackIn h gap fun t mem => (off t mem).2
  have args : StreamArguments p H M w m .destroy := by
    simp only [StreamArguments, w7]
    exact ⟨⟨bs, h.stream⟩, gap.mono (deep_part w4)⟩
  refine (call link df w4 stack .destroy cover (h.texts.step.owned stackTaken) args).mono ?_
  rintro t ⟨back, step⟩
  have step := step bs (by rw [w7]; exact h.stream)
  rw [w7] at step
  have step : Since H bs [(a, 376), streamDeep sp] 0 m t.mem := step.parts (by
    simpa using ⟨.inl .refl, .inr (deep_part w4)⟩)
  have texts := h.texts
  refine ⟨back, step.keeps, by
      simpa using (before.parts (by simpa using .inr .refl)).before step
        (fun q mem => ⟨q, mem, .refl⟩),
    texts.step.trans (d := 0) step (fun q mem => ⟨(h.stream.live q mem).1, h.new q mem⟩)
      fun q mem => .inl (two_in inside stackIn q mem), fun u mem => ?_,
    texts.new, texts.slot, texts.apart⟩
  exact (texts.live u mem).past step (texts.step.owned (texts.slot u mem))
    (by simpa using off u mem) (fun g gone => (h.new g gone).apart (texts.slot u mem))
    (h.others u mem)

end

end BtcLean.Impl.ISA.X86.Chain
