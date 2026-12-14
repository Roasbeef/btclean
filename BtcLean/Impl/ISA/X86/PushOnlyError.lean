import BtcLean.Impl.ISA.X86.PushOnlyReach
import BtcLean.Impl.ISA.X86.NextFailureAccess

/-!
  # Error support for the linked x86-64 push-only scanner

  A truncated push leads Next to construct a boxed error. The
  scanner tests the interface at offset 80, restores RBP and
  returns false without publishing the box to its caller.

  Checked claims:
  * The error helpers and opcode names remain available after
    a checked prefix of ordinary token reads.
  * A stopped tokenizer with a nonnil error returns false through
    the saved caller link.
-/

namespace BtcLean.Impl.ISA.X86.PushOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Scan (bottom Clear outerSpan)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

/-- The failed-read path has protected scanner code, saved words
and the two mapped Go error helpers. -/
structure ErrorSupport (p : Permissions) (protect : Word → Prop) (m : Memory)
    (sp : Word) : Prop where
  /-- Next has its runtime layout at the scanner's call depth. -/
  layout : Next.ErrorLayout protect (Next.ErrorReadable p) m (sp - 8) (sp + 8)
  /-- Any failed opcode can use its name fields and both helper links. -/
  access : ∀ op, Next.ErrorAccess p (sp - 8) op
  /-- The string routine occupies executable memory. -/
  concat : UserSpan p.executable btcdAMD64ConcatString4Base btcdAMD64ConcatString4.size
  /-- The boxing routine occupies executable memory. -/
  box : UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size
  /-- The two responses preserve the scanner's code. -/
  scanner : Span protect btcdAMD64PushOnlyBase btcdAMD64PushOnly.size
  /-- The two responses preserve the saved RBP and return link. -/
  caller : Span protect (sp + 96) 16

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {sp ra bp g data fs obj : Word} {bytes : List UInt8} {protect : Word → Prop}
  {s t : State}

/-- The live runtime images and opcode names at scanner entry also
hold at a reached Next call after any ordinary reads. -/
theorem ErrorSupport.after (support : ErrorSupport p protect s.mem sp)
    (h : Access p sp g data bytes) (path : CheckedTrace p s t)
    (keep : Framed s.mem t.mem (bottom sp) 248) :
    Next.ErrorLayout protect (Next.ErrorReadable p) t.mem (sp - 8) (sp + 8) := by
  have a := support.layout
  have safe : Clear sp btcdAMD64OpcodesBase (256 * 32) := h.tables.2.2.1
  have stable : Footprint.Preserves ⟨bottom sp, 248, Next.frame (sp - 8) + 120, sp + 8⟩
      protect s.mem t.mem := fun addr n _ away => keep addr n away.1
  exact { a with
    code := ⟨Eval.preserve path a.code.1 h.next, a.code.2⟩
    concat := ⟨Eval.preserve path a.concat.1 support.concat, a.concat.2⟩
    box := ⟨Eval.preserve path a.box.1 support.box, a.box.2⟩
    names := stable.names a.names a.table ⟨safe, safe.nested.2⟩ }

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- A stopped tokenizer with a nonnil error makes the scanner
return false without further stores. -/
theorem returnError (h : Access p sp g data bytes)
    (mapped : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m)
    (stack : r 4 = sp) (saved : readLE m (sp + 96) 8 = bp)
    (link : readLE m (sp + 104) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (low : r 46 = 0) (high : r 47 = 0)
    (stop : r 0 = 0) (err : HasError m (sp + 8) btcdAMD64ErrorITabBase obj) :
    RunToRet (some p) ⟨btcdAMD64PushOnlyBase + 91, r, f, m, fs⟩
      (Returned sp ra bp (r 14) fs (fun out => out = m) false) := by
  have ex : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64PushOnlyBase btcdAMD64PushOnly.size) :=
    Need.some.mpr h.scan
  have read := outerSpan h.read
  have itab : readLE m (sp + 80) 8 = btcdAMD64ErrorITabBase := by
    rw [← show sp + 8 + 72 = sp + 80 by rw [BitVec.add_assoc]; rfl]
    exact err.1
  x86_block mapped
  rw [stop, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, itab, stop, BitVec.reduceAdd]
  iterate 3 refine ⟨Spend.xSlot read (by decide), ?_⟩
  have target : (readLE m (sp + 104) 8).toNat < 2 ^ 47 := by rwa [link]
  exact ⟨target, ⟨link, rfl, saved, rfl, rfl, rfl, rfl⟩, low, high⟩

end BtcLean.Impl.ISA.X86.PushOnly
