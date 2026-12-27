import BtcLean.Impl.ISA.RV64.Parse.RefLayout
import BtcLean.Impl.ISA.X86.Parse.Parsed
import BtcLean.Impl.ISA.X86.Parse.TxMake

/-!
  # The end of the reader of a transaction on x86-64

  The two vectors on the stack are empty after the constructor, so there is
  nothing to destroy. The reader stores the shared pointer and returns.

  Checked claims:
  * `txLeave`: the reader returns with a finished pointer to the transaction in
    the shared pointer of its caller.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part part_slice)
open BtcLean.Impl.ISA.RV64.Parse (Made RowBlock StreamAt txLayout refLayout made_ref)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSha (Back)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v a b q : Word}
  {size c : Nat} {rest : List UInt8} {tx : Tx} {m0 m heap : Memory} {r : Nat → Word}
  {f : Flags}

set_option maxRecDepth 65536 in
/-- The code behind the constructor. The shared pointer of the caller was
empty. -/
theorem txLeave (site : TxSite p r (readLE m0 (r 4) 8) a b size)
    (owns0 : ReaderOwns H r a b (r 6) size 4920 4928 16 m0)
    (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m) (block : RowBlock H m0 q 144 m)
    (first : Since H [] [(a, 32), (r 4 - 4824#64, 4832)] 1 m0 m)
    (since : Since H [] [(a, 32), (r 4 - 4824#64, 4832)] c m heap)
    (empty : readLE m (r 6 + 8#64) 8 = 0#64) (t : State)
    (s : TxBuilt p lib H fs kind v (readLE m0 (r 4) 8) r m a b size q rest tx
      [(q + 16#64, 128), (r 4 - 4920#64, 4920)] heap t) :
    Leads p lib t fun t => Back ⟨coreAMD64ReadTxBase, r, f, m0, fs⟩ t ∧
      Since H [] [(a, 32), (r 6, 16), (r 4 - 4920#64, 4928)] (1 + c) m0 t.mem ∧
      StreamAt (user p) H a b size rest t.mem ∧ Made H refLayout (H.taken m0) (r 6) tx t.mem := by
  obtain ⟨pc, u, g, m2, f2⟩ := t
  have ⟨at_, tls, env, frame, feed, step, gone, made, here, there, u4, u5, df⟩ := s
  dsimp only at at_ tls env frame feed step gone made here there u4 u5 df
  subst at_ tls
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, result, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨s0, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have ⟨_, value⟩ := known
  have ⟨g1, g2, g3, g4, g5, g6⟩ := gone
  have offStack := block.apart owns0.stack
  have offResult := block.apart owns0.object
  have offStream := block.apart owns0.stream
  have offBytes := block.apart owns0.bytes
  have inner : Part (q + 16#64, 128) (q, 144) := part_slice (o := 16) (by decide)
  have old : readLE m2 (r 6 + 8#64) 8 = 0#64 := by
    have one := since.copy owns.object (by simpa using ⟨five.symm, by region⟩)
    have two := step.copy (since.owned owns.object)
      (by simpa using ⟨offResult.mono inner, by region⟩)
    clear made
    x_fact
  have code' := code .readTx
  x_run code'
  x_run code'
  x_run code'
  x_run code'
  x_run code'
  x_run code'
  x_run code'
  have own := step.owned (since.owned owns.object)
  refine leads_pause (known := fun out => Changes [(r 6, 16)] m2 out ∧
    readLE out (r 6) 8 = q + 16#64) ⟨by region, by x_fact⟩ fun m3 ⟨stores, ptr⟩ => ?_
  have last := Since.changes (H := H) stores (by simpa using own)
  have part : Part (r 4 - 4824#64, 4832) (r 4 - 4920#64, 4928) := by region
  have low : Part (r 4 - 4920#64, 4920) (r 4 - 4920#64, 4928) := by region
  have before : Since H [] [(a, 32), (r 6, 16), (r 4 - 4920#64, 4928)] 1 m0 m :=
    first.parts (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl .refl, .inr (.inr part)⟩)
  have all : Since H [] [(a, 32), (r 6, 16), (r 4 - 4920#64, 4928)] (1 + c + 0 + 0) m0 m3 :=
    (((before.inside since (by
      simp only [Covered, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, forall_eq_or_imp, forall_eq]
      exact ⟨.inl .refl, .inr (.inr part)⟩)).trans step
      (by simp) (by
        simpa using ⟨.inr fun y hit => block.fresh y (inner y hit), .inl (.inr (.inr low))⟩)).inside
      last (by simp [Covered, Part.refl]))
  have object : Shown (reads p) 8 (q + 16#64, 128) := by
    have := block.owned
    change Owned (reads p) (writes p) 8 (q, 144) at this
    exact (show Owned (reads p) (writes p) 8 (q + 16#64, 128) by region).toShown
  have inUse : H.Owned m3 (q + 16#64) 128 :=
    last.owned (step.owned (since.owned (taken_part block.taken inner)))
  have ref : Made H refLayout (H.taken m0) (r 6) tx m3 := made_ref
    ((made.since last (by simpa using fun y hit => owns.object.hit (r := (r 6, 16)) hit)
      (.copy (last.copy (step.owned (since.owned (taken_part block.taken inner)))
        fun x mem => by
          obtain rfl := List.mem_singleton.mp mem
          exact (offResult.mono inner).symm))).away
      fun y own => first.used y own (by simp [Outside]))
    ptr object inUse fun y hit => block.fresh y (inner y hit)
  have feed := feed.since last (by simpa using five) (by simpa using six)
  clear made
  exact .done ⟨⟨by x_fact, by x_value, by change Keeps [3, 5, 12, 13, 14, 15] _ _; x_keeps, rfl,
      by change Forward _; x_fact⟩, all.less (by omega), feed, ref⟩

end BtcLean.Impl.ISA.X86.Parse
