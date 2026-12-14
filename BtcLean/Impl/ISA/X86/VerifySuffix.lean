import BtcLean.Impl.ISA.X86.VerifyFromPk
import BtcLean.Impl.ISA.X86.VerifyLocking

/-!
  # Carrying the verifier inputs to the x86-64 locking call

  The verifier and helper images are present at entry. The two
  interpreter calls share a frame below the verifier's active slots.
  The allocation responses preserve live caller slots. The releases
  preserve the smaller frame still active at that point.

  Checked claims:
  * The witness view comes from the selected pointer and the supplied
    vector representation.
  * The original flags and the executed stores supply the template bits.
  * The linked prefix establishes the continuation for the locking call.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {m heap : Memory} {p : Permissions} {s t : State} {r : Nat → Word}
  {bias sp low fs canary ret data stop a err : Word} {live remaining : Word → Prop}
  {op : UInt8} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}

/-- The address chosen at entry when the caller passes a witness or null. -/
def selected (bias : Word) (r : Nat → Word) :=
  witness (bias + coreAMD64VerifyScriptBase) (r 2)

/-- The verifier suffix requires the loaded symbols and the caller data
that the interpreter and both allocations must preserve. -/
structure Suffix (p : Permissions) (live remaining : Word → Prop) (m : Memory)
    (bias sp low fs : Word) (r : Nat → Word) (flags : BtcLean.Script.Flags)
    (items : List (List UInt8)) : Prop where
  /-- Both deletes preserve a subset of the bytes live during allocation. -/
  subset : ∀ a, remaining a → live a
  /-- The verifier stays executable through the witness branch. -/
  text : TemplateText p m sp (bias + coreAMD64VerifyScriptBase) verdictCode
  /-- The verifier remains live through the last release. -/
  image : Span remaining (bias + coreAMD64VerifyScriptBase) verdictCode.size
  /-- The P2SH check is mapped at the same bias and remains live. -/
  p2sh : TemplateText p m sp (bias + coreAMD64IsPayToScriptHashBase) coreAMD64IsPayToScriptHash ∧
    Span live (bias + coreAMD64IsPayToScriptHashBase) coreAMD64IsPayToScriptHash.size
  /-- The witness check is mapped at the same bias and remains live. -/
  program : TemplateText p m sp (bias + coreAMD64IsWitnessProgramBase) coreAMD64IsWitnessProgram ∧
    Span live (bias + coreAMD64IsWitnessProgramBase) coreAMD64IsWitnessProgram.size
  /-- Sized delete is mapped at the same bias and remains live. -/
  release : Mapped (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete m ∧
    UserSpan p.executable (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete.size ∧
    Span remaining (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete.size
  /-- The entire caller frame including the return word is live during allocation. -/
  frame : Span live sp 2640
  /-- The active caller slots remain live during deallocation. -/
  active : Span remaining (sp + 1872#64) 768
  /-- Both deletes preserve the guard and the interpreter helpers cannot overwrite it. -/
  key : Span remaining (fs + 40) 8 ∧ DisjointRead low 136 (fs + 40) 8
  /-- A supplied error slot survives both releases. -/
  status : r 9 ≠ 0 → Span remaining (r 9) 4
  /-- The script object remains live outside the helper frame. -/
  script : Span live (r 6) 32 ∧ DisjointRead low 136 (r 6) 32
  /-- A null argument represents an empty witness. -/
  omitted : r 2 = 0 → items = []
  /-- The verifier inspects the two cursors only when witness checks apply. -/
  vector : flags.witness → Protected live low sp (r 9) (selected bias r) 16 ∧
    WitnessView p m (selected bias r) items.isEmpty
  /-- The caller passes the corresponding witness bit. -/
  flag : (r 1).truncate 32 &&& 2048 = witnessMask flags.witness
  /-- The caller passes the corresponding P2SH bit. -/
  bit : (r 1).truncate 32 &&& 1 = if flags.p2sh then 1 else 0
  /-- Witness validation implies P2SH. -/
  valid : flags.witness → flags.p2sh
  /-- The policy flag CLEANSTACK is off. -/
  off : (r 1).truncate 32 &&& 256 = 0

/-- The template code survives every checked store by the caller and the interpreter. -/
theorem TemplateText.preserved {code : Array (BitVec 8)} (h : TemplateText p s.mem sp a code)
    (path : CheckedTrace p s t) : TemplateText p t.mem sp a code :=
  ⟨Eval.preserve path h.1 h.2.1, h.2⟩

/-- The first interpreter and both call setups preserve the witness cursors. -/
theorem WitnessView.preserved {empty : Bool} (view : WitnessView p m a empty)
    (keep : Preserved sp err m heap) (away : Outside sp err a 16) :
    WitnessView p heap a empty :=
  view.after fun i hi => keep _ _ (away.field i 8 hi)

/-- The saved witness and P2SH bit seen by the second interpreter match
the caller's selection. The original stack pointers are both null. -/
theorem Suffix.inputs (h : Suffix p live remaining m bias sp low fs r flags items)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m t) :
    TemplateInputs p t.mem sp (r 6) (selected bias r) 0 0 flags.p2sh flags.witness
      items.isEmpty := by
  obtain ⟨_, keep, _, inputs, vectors, ptr, bit⟩ := start
  refine ⟨inputs.2.1, bit.trans h.bit, ?_, ?_, vectors.2.1, vectors.2.2.1, ptr,
    fun yes => (h.vector yes).2.preserved keep (h.vector yes).1.2.2,
    fun yes => (h.vector yes).1.2.2.1⟩
  · rw [inputs.2.2.2.1, h.flag]
  · rw [inputs.2.2.2.1, h.off]

/-- The larger prefix contains all bytes of the cleanup routine. -/
theorem livePrefix {base : Word} (image : Span remaining base verdictCode.size) :
    Span remaining base part.size := by
  have fits : 0 + part.size ≤ verdictCode.size := by decide +kernel
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using image.field 0 part.size fits

/-- The verifier prefix preserves the delete target, guard and caller
link and supplies the saved fields used by both releases. -/
theorem Suffix.cleanup (h : Suffix p live remaining s.mem bias sp low fs r flags items)
    (ctx : Context p s.mem bias sp fs (r 9) canary) (stack : r 4 = sp + 2632)
    (link : Link p s.mem sp (r 9) ret)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t) :
    Cleanup p remaining (bias + coreAMD64VerifyScriptBase) sp fs canary ret r t.mem := by
  have now := ctx.after path start.2.1
  have release := h.release
  rw [← releaseLocation bias] at release
  have saved := start.2.2.1
  have align : (sp + 1864#64).toNat % 16 = 8 := by
    have := ctx.aligned
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨⟨now.text, now.exec, livePrefix h.image⟩,
    ⟨Eval.preserve path release.1 release.2.1, release.2⟩,
    ctx.read, ctx.write, h.active, align, stack, link.after start.2.1,
    saved, ctx.tls, ctx.away, h.key.1, now.value⟩

/-- With the original link and initialized guard, the verifier's
checked prefix establishes every saved field needed at the locking
call, including the active slots required for the two sized deletes. -/
theorem Suffix.continuation (h : Suffix p live remaining s.mem bias sp low fs r flags items)
    (ctx : Context p s.mem bias sp fs (r 9) canary) (stack : r 4 = sp + 2632)
    (link : Link p s.mem sp (r 9) ret)
    (pk : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop [op])
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t) :
    Continuation p live remaining (bias + coreAMD64VerifyScriptBase)
      sp low fs canary ret (selected bias r) r flags.p2sh flags.witness items.isEmpty t.mem := by
  have current := pk.after path start.2.1
  have shapes := shapeLocations bias
  dsimp only at shapes
  have p2sh := h.p2sh
  have program := h.program
  rw [← shapes.1] at p2sh
  rw [← shapes.2] at program
  have copy : Backup t.mem sp := start.2.2.2.2.1.2.2.2.2
  refine ⟨h.subset, h.frame, ?_, h.inputs start, copy, h.valid, h.image.mono h.subset,
    p2sh.2, program.2, ⟨h.script.1, h.script.2, pk.object⟩,
    fun yes => (h.vector yes).1, ?_, h.key.2, ctx.status, h.status⟩
  · exact ⟨h.text.preserved path, p2sh.1.preserved path, program.1.preserved path,
      ctx.read, ctx.write, ctx.aligned, ctx.tls, ctx.away.1, pk.size, pk.object.1,
      data, 1, current.storage, by decide⟩
  · exact h.cleanup ctx stack link path start

end BtcLean.Impl.ISA.X86.Verify
