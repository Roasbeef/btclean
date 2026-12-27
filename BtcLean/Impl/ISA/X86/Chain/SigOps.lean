import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.X86.SigOps

/-!
  # The signature-operation count of a script in Core on x86-64

  `CScript::GetSigOpCount` has a proof on the first machine. Here it gets the
  form that the callers in block validation use.

  Checked claims:
  * `leads_sigOpCount`: for every script below 2^31 bytes the function returns
    the low 32 bits of the specified count.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Chain (ScriptAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (zx)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {bytes : List UInt8} {accurate : Bool}

private theorem same_reader : coreAMD64GetScriptOp = TokenizerImages.coreAMD64GetOp := by
  delta coreAMD64GetScriptOp TokenizerImages.coreAMD64GetOp
  exact Eq.refl _

private theorem same_counter : coreAMD64SigOpCount = TokenizerImages.coreAMD64SigOps := by
  delta coreAMD64SigOpCount TokenizerImages.coreAMD64SigOps
  exact Eq.refl _

/-- A return of the first machine is a run of the wide one. It keeps the direction flag. -/
theorem leads_returns {s : State} {post : State → Prop} (h : Returns p s post) :
    Leads p lib s fun t => post t ∧ t.directionFlag = s.directionFlag := by
  obtain ⟨before, after, path, _, last, ok⟩ := h
  have all : CheckedTrace p s after := path.tail last
  exact ISA.Served.code (Trace.of all) (.done ⟨ok, CheckedTrace.direction all⟩)

/-- Executable code is never written. -/
theorem fixed_text {i : CodeImage} (h : Loaded p i m) :
    Fixed (writes p) (i.base, i.bytes.size) := fun x hit => by
  obtain ⟨j, lt, rfl⟩ := hit.offset
  exact (user p).protectedCode _ (h.2.2 j lt)

/-- `CScript::GetSigOpCount` returns the low half of the count. SIL is the
accuracy flag. -/
theorem leads_sigOpCount (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 168#64, 168)) (top : Shown (reads p) 8 (r 4, 8))
    (script : ScriptAt (user p) (r 7) bytes m)
    (flag : (r 6).setWidth 8 = if accurate then 1 else 0) :
    Leads p lib ⟨coreAMD64SigOpCountBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64SigOpCountBase, r, f, m, fs⟩ [(r 4 - 168#64, 168)] fun q _ =>
        q 0 = zx (word (sigOpCount accurate bytes))) := by
  obtain ⟨object, small, data, stored, text⟩ := script
  have shown : Shown (reads p) 8 (r 7, 32) := object.shown
  have reader := code .getScriptOp
  have counter := code .sigOpCount
  have textReader := fixed_text reader
  have textCounter := fixed_text counter
  simp only [CoreBlockAMD64.image, same_reader] at reader textReader
  simp only [CoreBlockAMD64.image, same_counter] at counter textCounter
  have low : r 4 - 72 - word 96 = r 4 - 168#64 := by
    unfold word
    bv_omega
  have clear {a : Word} {n : Nat} (fix : Fixed (writes p) (a, n)) :
      Core.Count.External (r 4 - 72) 96 72 a n := by
    unfold Core.Count.External
    rw [low]
    exact (apart_fixed fix stack.write .refl .refl).reads
  have span {permit : Word → Prop} (h : Span permit (r 4 - 168#64) 168) :
      Span permit (r 4 - 72) 72 ∧ Span permit (r 4 - 72 - word 96) 96 := by
    refine ⟨?_, ?_⟩
    · have := h.field 96 72 (by decide)
      rwa [← low, word, BitVec.sub_add_cancel] at this
    · rw [low]
      have := h.field 0 96 (by decide)
      rwa [BitVec.add_zero] at this
  have view : Core.ScriptRange m data (data + word bytes.length) bytes := by
    refine ⟨?_, small, text.same⟩
    have := text.room
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have start : 0 + TokenizerImages.coreAMD64SigOpsBase = coreAMD64SigOpCountBase := by decide
  have target : SigOps.target coreAMD64SigOpCountBase = coreAMD64GetScriptOpBase := by decide
  have run := SigOps.checked_word (perm := p) 0 r m fs f data (data + word bytes.length) bytes
    accurate
  rw [start] at run
  unfold SigOps.Input at run
  rw [target] at run
  replace run := run ⟨counter.1, reader.1, stored, view, clear textCounter,
    clear textReader, clear object.fixed, clear text.given.fixed,
    clear host.guardFixed⟩ flag
  have lower := (span stack.read).1
  have whole : Span (reads p) (r 4 - 72) 80 := by
    have small : (r 4 - 72).toNat < 2 ^ 47 := by
      have := (lower.2 0 (by decide)).1
      rwa [BitVec.add_zero] at this
    refine ⟨by omega, fun i lt => ?_⟩
    by_cases h : i < 72
    · exact lower.2 i h
    · have := top.read.2 (i - 72) (by omega)
      rwa [show r 4 + BitVec.ofNat 64 (i - 72) = r 4 - 72 + BitVec.ofNat 64 i by bv_omega] at this
  have pointer : Span (reads p) (r 7) 8 := by region
  have tag : Span (reads p) (r 7 + 28#64) 4 := by region
  replace run := run ⟨counter.2, by rw [target]; exact reader.2, host.guard.read, pointer,
    tag, whole, (span stack.write).1, (span stack.read).2, (span stack.write).2⟩
    text.given.shown.read link
  refine (leads_returns run).mono fun t done => ?_
  obtain ⟨⟨pc, tls, ⟨h4, h3, h5, h12, h13, h14, h15⟩, value, frame⟩, same⟩ := done
  refine ⟨pc, h4, fun j mem => ?_, tls, same.trans df, .framed frame (.head _), value⟩
  simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The inaccurate count. -/
theorem leads_looseCount (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 168#64, 168)) (top : Shown (reads p) 8 (r 4, 8))
    (script : ScriptAt (user p) (r 7) bytes m) (flag : r 6 = 0#64) :
    Leads p lib ⟨coreAMD64SigOpCountBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64SigOpCountBase, r, f, m, fs⟩ [(r 4 - 168#64, 168)] fun q _ =>
        q 0 = zx (word (sigOpCount false bytes))) :=
  leads_sigOpCount host code link df stack top script (by rw [flag]; rfl)

end BtcLean.Impl.ISA.X86.Chain
