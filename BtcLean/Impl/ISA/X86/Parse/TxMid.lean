import BtcLean.Impl.ISA.X86.Parse.ParseHost
import BtcLean.Impl.ISA.X86.Parse.ReaderFrame
import BtcLean.Impl.ISA.X86.Parse.TxSite

/-!
  # The reader of a transaction between two calls on x86-64

  Checked claims:
  * `TxMid.next`: a step that leaves the locals of the reader alone keeps the
    state.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part copy_slice)
open BtcLean.Impl.ISA.RV64.Parse (StreamAt PairAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

/-- What the reader of a transaction keeps from one call to the next: the version
`ver` is read, the shared block is at `q`, and `rest` is left of the stream. -/
structure TxMid (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (q : Word) (ver : UInt32) (c : Nat)
    (rest : List UInt8) (heap : Memory) : Prop where
  /-- The code, the library and the constants. -/
  env : ParseHost p lib H fs kind v heap
  /-- The saved registers. -/
  frame : ReaderFrame r v l heap
  /-- The stream. -/
  feed : StreamAt (user p) H a b size rest heap
  /-- The argument. -/
  pair : PairAt (user p) H (r 7) a heap
  /-- What has changed. -/
  since : Since H [] [(a, 32), (r 4 - 4824#64, 4832)] c m heap
  /-- The spilled argument. -/
  argument : readLE heap (r 4 - 304#64) 8 = r 7
  /-- The address of the vector of outputs. -/
  outPlace : readLE heap (r 4 - 256#64) 8 = r 4 - 96#64
  /-- The address of the vector of inputs. -/
  inPlace : readLE heap (r 4 - 248#64) 8 = r 4 - 120#64
  /-- The address of the shared block. -/
  here : readLE heap (r 4 - 240#64) 8 = q
  /-- The address of the shared pointer. -/
  there : readLE heap (r 4 - 232#64) 8 = r 6
  /-- The version. -/
  version : readLE heap (r 4 - 72#64) 4 = ver.toBitVec.setWidth 64

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b q : Word}
  {size c n : Nat} {ver : UInt32} {rest rest' : List UInt8} {m heap out : Memory}
  {r : Nat → Word} {S : List (Word × Nat)}

/-- The state counts from now on. -/
theorem TxMid.rebase (s : TxMid p lib H fs kind v l r m a b size q ver c rest heap) :
    TxMid p lib H fs kind v l r heap a b size q ver 0 rest heap :=
  { s with since := .refl }

/-- One more step. It leaves the locals that matter alone. -/
theorem TxMid.next (s : TxMid p lib H fs kind v l r m a b size q ver c rest heap)
    (site : TxSite p r l a b size) (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m)
    (step : Since H [] S n heap out) (env : ParseHost p lib H fs kind v out)
    (feed : StreamAt (user p) H a b size rest' out)
    (inside : Covered S [(a, 32), (r 4 - 4824#64, 4832)])
    (one : ∀ q ∈ S, Apart q (r 4 - 72#64, 4))
    (saves : ∀ q ∈ S, Apart q (r 4 - 64#64, 72)) (two : ∀ q ∈ S, Apart q (r 4 - 304#64, 8))
    (three : ∀ q ∈ S, Apart q (r 4 - 256#64, 32)) :
    TxMid p lib H fs kind v l r m a b size q ver (c + n) rest' out := by
  have ⟨_, frame, _, pair, since, argument, outPlace, inPlace, here, there, version⟩ := s
  have ⟨_, stack, _, _, _, _, four, _, _, _, eight⟩ := site
  have low := since.owned owns.stack
  have high := step.copy (taken_part low (b := r 4 - 72#64) (k := 4) (by region)) one
  have pushed := step.copy (taken_part low (b := r 4 - 64#64) (k := 72) (by region)) saves
  have spill := step.copy (taken_part low (b := r 4 - 304#64) (k := 8) (by region)) two
  have words := step.copy (taken_part low (b := r 4 - 256#64) (k := 32) (by region)) three
  have saved : ReaderFrame r v l out := by
    have ⟨s0, s15, s14, s13, s12, s5, s3, sg⟩ := frame
    constructor <;> x_fact
  refine ⟨env, saved, feed, pair.since step ?_, since.inside step inside,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x mem y hit
    obtain ⟨t, own, part⟩ := inside x mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at own
    rcases own with rfl | rfl
    · exact eight y (part y hit)
    · exact four y (by
        have low : Part (r 4 - 4824#64, 4832) (r 4 - 4920#64, 4928) := by region
        exact low y (part y hit))
  · x_fact
  · x_fact
  · x_fact
  · x_fact
  · x_fact
  · x_fact

/-- A call of one of the readers. It writes the addresses of the two vectors
again and pushes its return address. -/
theorem TxMid.called (s : TxMid p lib H fs kind v l r m a b size q ver c rest heap)
    (site : TxSite p r l a b size) (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m)
    (changes : Changes [(r 4 - 256#64, 8), (r 4 - 248#64, 8), (r 4 - 320#64, 8)] heap out)
    (outPlace : readLE out (r 4 - 256#64) 8 = r 4 - 96#64)
    (inPlace : readLE out (r 4 - 248#64) 8 = r 4 - 120#64)
    (env : ParseHost p lib H fs kind v out) :
    TxMid p lib H fs kind v l r m a b size q ver c rest out := by
  have ⟨_, frame, feed, pair, since, argument, _, _, here, there, version⟩ := s
  have ⟨_, stack, _, one, two, _, four, _, _, _, _⟩ := site
  have low := since.owned owns.stack
  have step := Since.changes (H := H) changes (by
    simpa using ⟨taken_part low (b := r 4 - 256#64) (k := 8) (by region),
      taken_part low (b := r 4 - 248#64) (k := 8) (by region),
      taken_part low (b := r 4 - 320#64) (k := 8) (by region)⟩)
  have inner (x : Word) (k : Nat) (part : Part (x, k) (r 4 - 4920#64, 4928)) :
      Apart (x, k) (a, 32) ∧ Apart (x, k) (b, size) ∧ Apart (x, k) (r 7, 16) :=
    ⟨one.mono part, two.mono part, four.mono part⟩
  have first := inner (r 4 - 256#64) 8 (by region)
  have second := inner (r 4 - 248#64) 8 (by region)
  have third := inner (r 4 - 320#64) 8 (by region)
  have spill := step.copy (taken_part low (b := r 4 - 304#64) (k := 8) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have high := step.copy (taken_part low (b := r 4 - 240#64) (k := 240 + 8) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have saved : ReaderFrame r v l out := by
    have ⟨s0, s15, s14, s13, s12, s5, s3, sg⟩ := frame
    constructor <;> x_fact
  refine ⟨env, saved,
    feed.since step (by simpa using ⟨first.1, second.1, third.1⟩)
      (by simpa using ⟨first.2.1, second.2.1, third.2.1⟩),
    pair.since step (by simpa using ⟨first.2.2, second.2.2, third.2.2⟩),
    (since.trans step (by simp) (by
      simpa using ⟨.inl (.inr (by region)), .inl (.inr (by region)),
        .inl (.inr (by region))⟩)).less (by omega),
    by x_fact, outPlace, inPlace, by x_fact, by x_fact, by x_fact⟩

end BtcLean.Impl.ISA.X86.Parse
