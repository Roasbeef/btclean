import BtcLean.Impl.ISA.X86.VerifySavedRelease

/-!
  # The caller's live x86-64 words before and after saved stack release

  Both interpreters and the deep copy preserve the original return
  link, canary, code and active caller frame. The two saved stack
  deletes also retain the original stack's element header.

  Checked claims:
  * The caller has the linked destructor and the state required to
    return after the template checks.
  * The saved stack releases preserve the original main allocation
    and its size for the last two deletes.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Both owned)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m out : Memory} {f : Flags}
  {bias sp low fs canary ret buf src dst ptr : Word} {n : Nat}
  {live remaining : Word → Prop} {response : State → Option State} {s t u w : State}
  {flags : Script.Flags} {items : List (List UInt8)}

/-- The first interpreter, saved copy, and locking call preserve the
loaded destructor, return word, registers and TLS guard. -/
theorem Suffix.savedCleanup (h : Suffix p live remaining m bias sp low fs r flags items)
    (ctx : Context p m bias sp fs (r 9) canary) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (depth : sp = low + 136)
    (path : CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s)
    (run : Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf src s t)
    (copy : Copied live (bias + coreAMD64VerifyScriptBase) sp buf src dst ptr t u)
    (setup : CheckedTrace p u w)
    (back : SavedBack live (bias + coreAMD64VerifyScriptBase) sp low fs canary
      r m buf src dst ptr n w) :
    Cleanup p remaining (bias + coreAMD64VerifyScriptBase) sp fs canary ret r w.mem := by
  obtain ⟨_, _, _, _, _, _, saved, _, _, _, _, keep⟩ := back
  have slot : Protected live low sp (r 9) (sp + 2632#64) 8 := by
    refine ⟨h.frame.field 2632 8 (by decide), ?_, link.2.1⟩
    intro i hi
    rw [depth, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm low, BitVec.add_sub_cancel,
      BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 136 ≤ (136 + (2632 + i % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  have key : Protected live low sp (r 9) (fs + 40) 8 :=
    ⟨h.key.1.mono h.subset, h.key.2, ctx.away⟩
  have align : (sp + 1864#64).toNat % 16 = 8 := by
    have := ctx.aligned
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have release := h.release
  rw [← releaseLocation bias] at release
  have code := livePrefix h.image
  exact ⟨⟨savedImage path run copy setup ctx.text ctx.exec ctx.safe (code.mono h.subset),
      ctx.exec, code⟩,
    ⟨savedImage path run copy setup release.1 release.2.1
      (by
        intro i hi
        by_contra! bad
        have write := (ctx.write.2 _ bad).2
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm sp,
          BitVec.sub_add_cancel] at write
        exact p.protectedCode _ (release.2.1.2 i hi).2 write)
      (release.2.2.mono h.subset), release.2⟩,
    ctx.read, ctx.write, h.active, align, stack,
    ⟨link.1, link.2.1, (keep _ _ slot).trans link.2.2.1, link.2.2.2⟩,
    saved, ctx.tls, ctx.away, h.key.1, (keep _ _ key).trans ctx.value⟩

/-- The main element's two payload pointers survive the release of
the saved stack as the original header stays live. The main stack
capacity word lies above every spill. -/
theorem Retained.mainItem
    (keep : Retained (sourceLive remaining buf src) sp m out)
    (active : Span remaining (sp + 1872#64) 768)
    (alloc : StackMove.Allocation (owned live buf) p src)
    (away : DisjointRead sp 2632 src 24)
    (item : OneItem p m sp src buf 1) : OneItem p out sp src buf 1 := by
  have span : Span (sourceLive remaining buf src) src 24 := elementSpan alloc
  have gap := away.storeField 1864 104 (by decide)
  have start : readLE out src 8 = readLE m src 8 := by
    simpa using keep _ _ (span.field 0 8 (by decide)) (gap.field 0 8 (by decide))
  have size := keep.slot (sourceSpan active) 2000#64 (by decide) (by decide)
  obtain ⟨nz, read, limit, ptr, cap⟩ := item
  exact ⟨nz, read, size.trans limit, start.trans ptr,
    (keep _ _ (span.field 16 8 (by decide)) (gap.field 16 8 (by decide))).trans cap⟩

end BtcLean.Impl.ISA.X86.Verify
