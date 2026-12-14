import BtcLean.Impl.ISA.RV64.VerifySavedTemplates

/-!
  # RV64 template decisions with a saved stack

  Checked claims:
  * The source number passes the linked stack truth test.
  * The P2SH check fails. With witness checking enabled, the
    witness template also fails and the witness must be empty.
  * Both vector headers, their bytes and the caller's guard and
    saved registers remain available to the destructor.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Numeric (owned own Success Both ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop buf fresh dst ptr a : Word} {count n k : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {flags : Script.Flags} {witness : List (List UInt8)} {remaining : Word → Prop}

/-- With both copies live on return from the second interpreter, the
linked truth and template checks select the unexpected witness branch
exactly when witness checking is on and the witness is nonempty. -/
theorem testSavedTemplates
    (pos : 0 < n) (bound : n ≤ 16)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (h : Legacy p live remaining m bias sp low guard r)
    (suffix : Suffix p live remaining m bias sp low guard r flags witness)
    (tests : TemplateEnv p s.mem (bias + coreRV64VerifyScriptBase) sp (templateLow sp)
      guard (selected bias r) r flags.witness witness.isEmpty)
    (safe : ClearSafe (bias + coreRV64VerifyScriptBase) sp (selected bias r) r flags.witness)
    (byte : Number.Allocation live p buf)
    (item : StackMove.Allocation (owned live buf) p fresh)
    (vec : StackMove.Allocation (sourceLive live buf fresh) p dst)
    (alloc : Number.Allocation (vectorLive live buf fresh dst) p ptr)
    (pc : s.pc = bias + coreRV64VerifyScriptBase + 328) (yes : s.regs 10 = 1)
    (chosen : s.regs 18 = selected bias r) (args : Live r sp guard s.regs)
    (bit : readLE s.mem (sp + 8) 8 = 1) (stable : Saved s.mem sp canary r)
    (both : SavedNumber sp buf fresh dst ptr n s.mem)
    (keep : ∀ a len, Protected live sp low (r 15) a len → readLE s.mem a len = readLE m a len) :
    CheckedArrives p s (fun t =>
      Decision (bias + coreRV64VerifyScriptBase) sp guard r t.mem
        (!(flags.witness && !witness.isEmpty)) t ∧
      TemplateText p t.mem (templateLow sp) (bias + coreRV64VerifyScriptBase) verdictCode ∧
      Cleanup p remaining (bias + coreRV64VerifyScriptBase) sp guard canary r t.mem ∧
      SavedNumber sp buf fresh dst ptr n t.mem ∧ readLE t.mem (sp + 104) 8 = 0 ∧
      ∀ a len, Protected live sp low (r 15) a len → readLE t.mem a len = readLE m a len) := by
  obtain ⟨pc', regs, old⟩ := s
  dsimp only at pc yes chosen args bit stable both keep tests
  subst pc'
  obtain ⟨code, _, span, cleanup⟩ := h.decision num loaded frames env stack link stable keep
  obtain ⟨mapped, access, _⟩ := truthPrefix code span
  obtain ⟨u, first, truth⟩ := positiveItem mapped frames.1 (loaded.context frames).words
    args yes pos bound byte item both.1 both.2.2.1 access
  have eq : u.mem = old := truth.2.1
  obtain ⟨t, second, route, result⟩ :=
    routeShort (p2sh := true) (s := u) (by rw [eq]; exact tests) safe truth chosen
      suffix.flag (by rw [eq]; exact bit) (fun _ => rfl) suffix.off
  have trace := first.trans second
  have frame := h.frame.mono h.subset
  have front := numberOutside num frame (fun _ x => x) byte
  have elem := numberOutside num frame (fun _ x => .inl x) item
  have rear := numberOutside num frame (fun _ x => .inl (.inl x)) vec
  have target := numberOutside num frame (fun _ x => .inl (.inl (.inl x))) alloc
  refine ⟨t, trace, result, code.executed trace,
    cleanup.routed trace route env.value.2.2.clear env.value.2.2.templates,
    both.routed route pos bound front elem rear target, route.2.2.2, ?_⟩
  intro a len protectedRead
  exact (route.2.2.1 a len protectedRead.2.2.clear protectedRead.2.2.templates).trans
    (keep a len protectedRead)

/-- For the nonempty OP_NOP locking script, the truth and template
checks select rejection exactly for an unexpected witness. -/
theorem testSavedNumber
    (pos : 0 < n) (bound : n ≤ 16)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (h : Legacy p live remaining m bias sp low guard r)
    (suffix : Suffix p live remaining m bias sp low guard r flags witness)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11)
      data stop (List.replicate (k + 1) 97))
    (readable : Span p.readable data (k + 1))
    (object : Protected live sp low (r 15) (r 11) 32)
    (script : Protected live sp low (r 15) data (k + 1))
    (byte : Number.Allocation live p buf)
    (item : StackMove.Allocation (owned live buf) p fresh)
    (vec : StackMove.Allocation (sourceLive live buf fresh) p dst)
    (alloc : Number.Allocation (vectorLive live buf fresh dst) p ptr)
    (pc : s.pc = bias + coreRV64VerifyScriptBase + 328) (yes : s.regs 10 = 1)
    (chosen : s.regs 18 = selected bias r) (args : Live r sp guard s.regs)
    (bit : readLE s.mem (sp + 8) 8 = 1) (stable : Saved s.mem sp canary r)
    (both : SavedNumber sp buf fresh dst ptr n s.mem)
    (keep : ∀ a len, Protected live sp low (r 15) a len → readLE s.mem a len = readLE m a len) :
    CheckedArrives p s (fun t =>
      Decision (bias + coreRV64VerifyScriptBase) sp guard r t.mem
        (!(flags.witness && !witness.isEmpty)) t ∧
      TemplateText p t.mem (templateLow sp) (bias + coreRV64VerifyScriptBase) verdictCode ∧
      Cleanup p remaining (bias + coreRV64VerifyScriptBase) sp guard canary r t.mem ∧
      SavedNumber sp buf fresh dst ptr n t.mem ∧ readLE t.mem (sp + 104) 8 = 0 ∧
      ∀ a len, Protected live sp low (r 15) a len → readLE t.mem a len = readLE m a len) := by
  obtain ⟨tests, safe⟩ := suffix.savedTests (t := s) loaded frames env locking
    readable object script num.number.write keep
  exact testSavedTemplates pos bound loaded frames env stack link num h suffix tests safe
    byte item vec alloc pc yes chosen args bit stable both keep

end BtcLean.Impl.ISA.RV64.Verify
