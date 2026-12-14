import BtcLean.Impl.ISA.X86.VerifyCopySource

/-!
  # The two allocator responses in the x86-64 P2SH copy

  The first response is for a reached allocation of 24 bytes. The
  second requires the checked path through that allocation and the
  actual pointer it returned. Both responses pop the common link.

  Checked claims:
  * The verifier's stack bounds and saved P2SH bit survive a response.
  * The original element and byte remain available across the calls.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open Eval.Numeric (ViaNew)

/-- A mapped operator new entry with the requested size, aligned stack
and the readable continuation written by the current CALL. -/
def CopyCall (p : Permissions) (base sp link size : Word) (s : State) : Prop :=
  s.pc = base + 0x2cf370 ∧ Mapped s.pc coreAMD64OperatorNew s.mem ∧
    UserSpan p.executable s.pc coreAMD64OperatorNew.size ∧ s.regs 4 = sp + 1864 ∧
    (s.regs 4).toNat % 16 = 8 ∧ UserSpan p.readable (s.regs 4) 8 ∧
    readLE s.mem (s.regs 4) 8 = base + link ∧ s.regs 7 = size

/-- The checked first allocation takes the caller to the second call
or a later point before the second response. -/
def ViaCopyVector (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp buf src dst : Word) (s t : State) : Prop :=
  ViaNew p (betweenCalls (sourceLive live buf src) sp) response (base + 0x2cf370)
    (base + 1302) (sp + 1864) 24 dst s t ∧
    StackMove.Allocation (sourceLive live buf src) p dst

/-- Each reached allocation returns normally with fresh storage. The
second may reuse the retired interpreter frame but keeps the first
allocation's header live. -/
def CopyRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp buf src : Word) (s : State) : Prop :=
  (∀ call, CheckedTrace p s call → CopyCall p base sp 1302 24 call →
    ∃ back, response call = some back ∧
      GetOp.Resumes (betweenCalls (sourceLive live buf src) sp) call back ∧
      StackMove.Allocation (sourceLive live buf src) p (back.regs 0)) ∧
  ∀ dst call, ViaCopyVector p live response base sp buf src dst s call →
    CopyCall p base sp 1342 1 call →
    ∃ back, response call = some back ∧
      GetOp.Resumes (betweenCalls (vectorLive live buf src dst) sp) call back ∧
      Number.Allocation (vectorLive live buf src dst) p (back.regs 0)

/-- The spills made prior to the first allocation and the live reads
that stay intact until the saved copy is published. -/
def CopyFields (live : Word → Prop) (sp buf src : Word) (m out : Memory) : Prop :=
  readLE out (sp + 1904#64) 8 = src + 24 ∧ readLE out (sp + 1912#64) 8 = 24 ∧
    (readLE out (sp + 1896#64) 4).truncate 32 = 1 ∧
    Heap.Preserved (sourceLive live buf src) sp 1920 m out

variable {p : Permissions} {live : Word → Prop} {m out heap : Memory}
  {base sp buf src dst a : Word} {k : Nat}

/-- All writes below offset 1872 and outside live storage leave the
original item, frame slots and P2SH bit in place. -/
theorem CopyFields.after (h : CopyFields live sp buf src m heap) (frame : Span live sp 2632)
    (keep : Heap.Preserved (sourceLive live buf src) sp 1872 heap out) :
    CopyFields live sp buf src m out := by
  have all : Span (sourceLive live buf src) sp 2632 := sourceSpan frame
  refine ⟨(copySlot all keep (by decide) (by decide)).trans h.1,
    (copySlot all keep (by decide) (by decide)).trans h.2.1, ?_, ?_⟩
  · rw [copySlot all keep (by decide) (by decide)]
    exact h.2.2.1
  · exact h.2.2.2.trans (fun _ _ span safe =>
      keep _ _ span (fun i hi => le_trans (by decide : 1872 ≤ 1920) (safe i hi)))

/-- The original vector header is live and outside all caller spills. -/
theorem CopyFields.source (h : CopyFields live sp buf src m out)
    (env : CopyResources p live base sp buf src)
    (header : Output.Header m src buf (buf + 1) (buf + 1)) :
    Output.Header out src buf (buf + 1) (buf + 1) := by
  have span : Span (sourceLive live buf src) src 24 := elementSpan env.item
  have gap := stackPrefix (env.item.apart (env.frame.mono (fun _ x => .inl x))).flip
    (size := 1920) (by decide)
  exact header.after fun i hi => h.2.2.2 _ _ (span.field i 8 hi) (gap.field i 8 hi)

/-- Executable symbols needed after the calls have their original bytes. -/
theorem CopyFields.mapped {code : Array (BitVec 8)}
    (h : CopyFields live sp buf src m out)
    (env : CopyResources p live base sp buf src)
    (span : Span live a code.size) (ex : UserSpan p.executable a code.size)
    (image : Mapped a code m) : Mapped a code out :=
  h.2.2.2.mapped (sourceSpan span) (stackPrefix (env.safe ex) (by decide)) image

/-- Initializing the new header and pushing a link changes no live
source byte or protected caller slot. -/
theorem CopyFields.clear (h : CopyFields live sp buf src m out)
    (env : CopyResources p live base sp buf src)
    (vec : StackMove.Allocation (sourceLive live buf src) p dst) :
    CopyFields live sp buf src m
      (BtcLean.Impl.Btcd.RiscV.storeLE 8 (StackCopy.cleared out dst)
        (sp + 1864#64) (base + 1342)) := by
  have erased : Scan.Framed out (StackCopy.cleared out dst) dst 24 := by
    unfold StackCopy.cleared
    iterate 3 apply Scan.Framed.write (by decide)
    exact fun _ _ _ => rfl
  apply h.after env.frame
  intro a n safe away
  exact ((away.storeField 1864 8 (by decide)).read_store _ _).trans
    (erased _ _ (vec.apart safe))

end BtcLean.Impl.ISA.X86.Verify
