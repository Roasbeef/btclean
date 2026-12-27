import BtcLean.Impl.ISA.RV64.Parse.ReadScript
import BtcLean.Impl.ISA.RV64.Parse.StreamRead
import BtcLean.Impl.ISA.RV64.Parse.TxFits
import BtcLean.Impl.ISA.RV64.Parse.TxFlag
import BtcLean.Impl.ISA.X86.Parse.StreamRead
import BtcLean.Impl.ISA.X86.Parse.TxDraft

/-!
  # The flags of a transaction on x86-64

  If the first vector is empty the reader takes one more byte. A zero byte means
  that the second vector is empty too.

  Checked claims:
  * `txFlag`: after an empty vector of inputs the reader goes to the lock time,
    or to the reader of the two vectors behind the flags, or throws.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part copy_slice changes_copy copy_trans)
open BtcLean.Impl.ISA.RV64.Parse (Room StreamAt PairAt scriptRoom cost takeBytes_none takeBytes_some
  rest_empty made_empty fits_empty)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

/-- The function has read the flags `flags`, which are not zero. The two vectors
on its stack are still empty. -/
structure TxFlagged (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (q : Word) (ver : UInt32) (c : Nat)
    (flags : UInt8) (rest : List UInt8) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The state between two calls. -/
  mid : TxMid p lib H fs kind v l r m a b size q ver c rest heap
  /-- The flags. -/
  flag : readLE heap (r 4 - 201#64) 1 = flags.toBitVec.setWidth 64
  /-- The empty vector of inputs. -/
  ins : readLE heap (r 4 - 120#64) 8 = 0#64 ∧ readLE heap (r 4 - 112#64) 8 = 0#64 ∧
    readLE heap (r 4 - 104#64) 8 = 0#64
  /-- The empty vector of outputs. -/
  outs : readLE heap (r 4 - 96#64) 8 = 0#64 ∧ readLE heap (r 4 - 88#64) 8 = 0#64 ∧
    readLE heap (r 4 - 80#64) 8 = 0#64
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 312#64
  /-- The direction flag is clear. -/
  df : Forward u

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v a b q : Word}
  {size c most all : Nat} {ver : UInt32} {tail rest : List UInt8} {l : Word}
  {m heap : Memory} {r u : Nat → Word} {g : Flags}

set_option maxRecDepth 65536 in
/-- The flags. -/
theorem txFlag (site : TxSite p r l a b size) (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m)
    (whole : Room H m all) (enough : most + 100 + scriptRoom ≤ all)
    (s : TxMid p lib H fs kind v l r m a b size q ver c rest heap)
    (paid : c + 3 * rest.length ≤ most) (found : tail = 0x00 :: rest)
    (i1 : readLE heap (r 4 - 120#64) 8 = 0#64) (i2 : readLE heap (r 4 - 112#64) 8 = 0#64)
    (i3 : readLE heap (r 4 - 104#64) 8 = 0#64)
    (z1 : readLE heap (r 4 - 96#64) 8 = 0#64) (z2 : readLE heap (r 4 - 88#64) 8 = 0#64)
    (z3 : readLE heap (r 4 - 80#64) 8 = 0#64) (u4 : u 4 = r 4 - 312#64) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 942#64, u, g, heap, fs⟩ fun t =>
      TxDrafted p lib H fs kind v l r m a b size q ver most tail t ∨
      ∃ flags rest', rest = flags :: rest' ∧ flags ≠ 0 ∧ t.pc = coreAMD64ReadTxBase + 996#64 ∧
        t.fsBase = fs ∧
        TxFlagged p lib H fs kind v l r m a b size q ver c flags rest' t.regs t.mem := by
  have ⟨link, stack, _, one, two, three, four, _, _, _, eight⟩ := site
  have mid := s
  have ⟨env, frame, feed, pair, since, argument, outPlace, inPlace, here, there, version⟩ := s
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨pairShown, pairTaken, target⟩ := pair
  have second : RV64.Span (reads p) (r 7 + 8#64) 8 :=
    (RV64.Chain.shown_slice (o := 8) (k := 8) pairShown (by decide)).read
  have code' := code .readTx
  x_run code'
  refine leads_pause (known := fun out => Changes [(r 4 - 256#64, 8), (r 4 - 320#64, 8)] heap out ∧
    readLE out (r 4 - 256#64) 8 = r 4 - 96#64 ∧ readLE out (r 4 - 320#64) 8 = 2143875#64 ∧
    ParseHost p lib H fs kind v out) ⟨by region, by x_fact, by x_fact, env⟩
    fun m1 ⟨stores, outPlace1, back, env1⟩ => ?_
  have low := since.owned owns.stack
  have step1 := Since.changes (H := H) stores (by
    simpa using ⟨taken_part low (b := r 4 - 256#64) (k := 8) (by region),
      taken_part low (b := r 4 - 320#64) (k := 8) (by region)⟩)
  have low1 := step1.owned low
  have part : Part (r 4 - 4824#64, 4832) (r 4 - 4920#64, 4928) := by region
  have args := step1.copy (taken_part low (b := r 4 - 248#64) (k := 248 + 8) (by region))
    (by simpa using ⟨by region, by region⟩)
  have spill := step1.copy (taken_part low (b := r 4 - 304#64) (k := 8) (by region))
    (by simpa using ⟨by region, by region⟩)
  have feed1 := feed.since step1 (by simpa using
      ⟨(one.mono part).mono (by region), (one.mono part).mono (by region)⟩)
    (by simpa using ⟨(two.mono part).mono (by region), (two.mono part).mono (by region)⟩)
  have pair1 := PairAt.since ⟨pairShown, pairTaken, target⟩ step1 (by
    simpa using ⟨(four.mono part).mono (by region), (four.mono part).mono (by region)⟩)
  have frame1 : ReaderFrame r v l m1 := by
    have ⟨s0, s15, s14, s13, s12, s5, s3, sg⟩ := frame
    constructor <;> x_fact
  have mid1 : TxMid p lib H fs kind v l r m a b size q ver c rest m1 :=
    ⟨env1, frame1, feed1, pair1, (since.trans step1 (by simp) (by
      simpa using ⟨.inl (.inr (by region)), .inl (.inr (by region))⟩)).less (by omega), by
        x_fact, outPlace1,
      by x_fact, by x_fact, by x_fact, by x_fact⟩
  have left : Room H m1 (100 + scriptRoom) := whole.after mid1.since (by omega)
  x_read (leads_streamRead (n := 1) (d := r 4 + 18446744073709551427#64) (host := env1.host)
      (fail := env1.fail) (code := env1.code) (feed := feed1)
      (stackTaken := taken_part low1 (by x_side)) (dstTaken := taken_part low1 (by region))
      (room := left.less (by unfold scriptRoom; omega)))
    or (fun none _ thrown => .inl (.inr ⟨by
      rw [found, List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp (takeBytes_none none))]
      rfl, thrown⟩))
    with x rest1 q2 m2 taken less same step feed2 text
  obtain ⟨some, rfl, rfl⟩ := takeBytes_some taken
  obtain - | ⟨flags, rest'⟩ := rest
  · simp at some
  have byte : readLE m2 (r 4 + 18446744073709551427#64) 1 = flags.toBitVec.setWidth 64 := by
    have := text 0 (by simp)
    simp [Tokenizer.word] at this
    simp [readLE, this]
  have mid2 := mid1.next site owns step env1 feed2
    (by simpa [Covered] using ⟨.inl .refl, .inr (by region), .inr (by region)⟩)
    (by simpa using ⟨one.symm.mono_right (by region), by region, by region⟩)
    (by simpa using ⟨one.symm.mono_right (by region), by region, by region⟩)
    (by simpa using ⟨one.symm.mono_right (by region), by region, by region⟩)
    (by simpa using ⟨one.symm.mono_right (by region), by region, by region⟩)
  have code' := env1.code .readTx
  x_run code'
  have low2 := step.owned low1
  refine leads_pause (known := fun out => Changes [(r 4 - 201#64, 1)] m2 out ∧
    readLE out (r 4 - 201#64) 1 = flags.toBitVec.setWidth 64 ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact; bv_omega, env1⟩ fun m3 ⟨stores3, flag, env3⟩ => ?_
  have step3 := Since.changes (H := H) stores3
    (by simpa using taken_part low2 (b := r 4 - 201#64) (k := 1) (by region))
  have inner : Part (r 4 - 201#64, 1) (r 4 - 4920#64, 4928) := by region
  have feed3 := mid2.feed.since step3 (by simpa using one.mono inner)
    (by simpa using two.mono inner)
  have mid3 : TxMid p lib H fs kind v l r m a b size q ver c rest' m3 := by
    simpa [cost] using mid2.next site owns step3 env3 feed3
      (by simpa [Covered] using .inr (by region))
      (by simpa using by region) (by simpa using by region) (by simpa using by region)
      (by simpa using by region)
  have low3 := step3.owned low2
  have one' := step1.copy (taken_part low (b := r 4 - 120#64) (k := 48) (by region))
    (by simpa using ⟨by region, by region⟩)
  have two' := step.copy (taken_part low1 (b := r 4 - 120#64) (k := 48) (by region))
    (by simpa using ⟨one.symm.mono_right (by region), by region, by region⟩)
  have three' := step3.copy (taken_part low2 (b := r 4 - 120#64) (k := 48) (by region))
    (by simpa using by region)
  have headers : Copy heap m3 (r 4 - 120#64) (r 4 - 120#64) 48 :=
    copy_trans three' (copy_trans two' one')
  have i1' : readLE m3 (r 4 - 120#64) 8 = 0#64 := by x_fact
  have i2' : readLE m3 (r 4 - 112#64) 8 = 0#64 := by x_fact
  have i3' : readLE m3 (r 4 - 104#64) 8 = 0#64 := by x_fact
  have z1' : readLE m3 (r 4 - 96#64) 8 = 0#64 := by x_fact
  have z2' : readLE m3 (r 4 - 88#64) 8 = 0#64 := by x_fact
  have z3' : readLE m3 (r 4 - 80#64) 8 = 0#64 := by x_fact
  refine leads_branch (fun zero => ?_) fun other => ?_
  · obtain rfl : flags = 0 := by
      apply UInt8.toBitVec_inj.mp
      simpa using zero
    refine .done (.inl (.inl ⟨_, rest', [], [], fun time => .empty ver time, rfl, rfl,
      mid3, made_empty (by decide) i1' (by rwa [show r 4 - 120#64 + 8#64 = r 4 - 112#64 by
        bv_omega]), made_empty (by decide) z1' (by rwa [show r 4 - 96#64 + 8#64 = r 4 - 88#64 by
        bv_omega]), ?_, fun time => fits_empty, ?_, ?_, by x_fact, by x_fact⟩))
    · rw [found]
      exact rest_empty
    · simp only [List.length_cons] at paid
      omega
    · simp only [found, List.length_cons]
      omega
  · refine .done (.inr ⟨flags, rest', rfl, ?_, rfl, rfl, mid3, flag, ⟨i1', i2', i3'⟩,
      ⟨z1', z2', z3'⟩, by x_fact, by x_fact⟩)
    rintro rfl
    exact other rfl

end BtcLean.Impl.ISA.X86.Parse
