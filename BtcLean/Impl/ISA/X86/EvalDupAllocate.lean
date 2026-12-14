import BtcLean.Impl.ISA.X86.EvalDupSource

/-!
  # The actual x86-64 OP_DUP allocation

  The interpreter borrows the last 24 bytes of the nested helper
  area. The top word carries the return address. The two below it
  may be reused without allowing them in the new allocation.

  Checked claims:
  * The reached operator new call receives the inherited length.
  * Its response owns a separate destination and retains the
    source slot and all live bytes outside the scratch writes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {count : Nat} {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept)

/-- The temporary allocation uses the reached request and its actual
return address. The scheduler need only supply a successful reply there. -/
abbrev Allocated (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias sp old ptr : Word) (n : Nat) (s t : State) (count : Nat := 1) :=
  Numeric.ViaNew p (protectedAt live sp old count) response (bias + coreAMD64OperatorNewBase)
    (site bias + 93) (sp - 8) (word n) ptr s t

/-- The reached allocation preserves the live source and returns
storage outside the complete scratch area, including both spills. -/
def Allocator (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias sp old : Word) (n : Nat) (s : State) (count : Nat := 1) : Prop :=
  StackCopy.AllocatorAt p (protectedAt live sp old count) response (bias + coreAMD64StackCopyBase)
      (sp - 8) (site bias + 93) n s ∧
    ∀ ptr t, Allocated p live response bias sp old ptr n s t count → DisjointRead (sp - 24) 16 ptr n

/-- The checked code and protected span at the dispatch target
cover the main handler and both return sites. -/
theorem Source.code (env : Source p live m bias sp low fs canary stack old buf bytes count) :
    Mapped (site bias) handler m ∧ UserSpan p.executable (site bias) handler.size ∧
    Span (protectedAt live sp old count) (site bias) handler.size := by
  have fits : 6656 + 258 ≤ coreAMD64EvalScript.size := by decide +kernel
  rw [handler_eq]
  exact ⟨region_mapped env.image 6656 258, region_span env.exec fits,
    region_span (env.protect env.text (textAway env.caller.write env.exec)) fits⟩

private theorem allocPC (bias : Word) :
    site bias + 2967232 = bias + coreAMD64EvalScriptBase + 1094 + -0x677e6 + 0x33d460 := by
  simp only [site, BitVec.add_assoc]
  rfl

/-- The initialized temporary and its pushed link are the only
live locations that can change before the allocated buffer returns. -/
theorem acquire (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (runtime : Allocator p live response bias sp old bytes.length
      ⟨site bias, r, f, m, fs⟩ count) :
    ∃ (rs : Nat → Word) (flags : Flags) (out : Memory),
      Allocated p live response bias sp old (rs 0) bytes.length ⟨site bias, r, f, m, fs⟩
        ⟨site bias + 93, rs, flags, out, fs⟩ count ∧
      DataAllocation (beforeMove live old count) p (rs 0) bytes.length ∧
      rs 4 = sp ∧ rs 5 = sp + 1840 ∧ rs 12 = r 12 ∧ rs 3 = word bytes.length ∧
      rs 13 = lastSlot old count ∧
      SpareKept (protectedAt live sp old count) sp (sp + 736#64) m out := by
  have lowPC : (site bias + 2967232).toNat < 2 ^ 47 := by
    rw [allocPC]
    rw [← BitVec.add_zero (bias + coreAMD64EvalScriptBase + 1094 + -0x677e6 + 0x33d460)]
    exact (env.caller.entry.2 0 (by decide +kernel)).1
  obtain ⟨_, call, run, pc, seg, rsp, saved, len, size, src, obj, state⟩ :=
    request (fs := fs) (f := f) env.code.1 top bp env.aligned env.frame.1 env.frame.2.1
      env.link.2.1 env.arg env.caller.output.2.1 env.head env.read env.item.1.1
      env.item.1.2.1 env.size.1 env.size.2 lowPC env.code.2.1 env.occupied
  rw [addZero] at run
  rw [allocPC] at pc
  have text : Mapped call.pc coreAMD64OperatorNew call.mem := by
    rw [pc]
    exact preserve run env.caller.alloc.mapped env.caller.entry
  have ex : UserSpan p.executable call.pc coreAMD64OperatorNew.size := by
    rw [pc]
    exact env.caller.entry
  have addr : readLE call.mem (sp - 8) 8 = site bias + 93 := by
    rw [state]
    exact Scan.read_eight ..
  rw [Eval.Copy.copyLocation] at pc
  obtain ⟨⟨back, rs, flags, out, tls⟩, reply, returned, fresh⟩ :=
    runtime.1 call run pc text ex rsp env.link.2.2.2 addr size
  obtain ⟨whereAt, cur, thread, held, keep⟩ := id returned
  dsimp only at whereAt cur thread held keep fresh
  rw [rsp, addr] at whereAt
  rw [rsp, BitVec.sub_add_cancel] at cur
  rw [seg] at thread
  subst back tls
  have via : Allocated p live response bias sp old (rs 0) bytes.length
      ⟨site bias, r, f, m, fs⟩ ⟨site bias + 93, rs, flags, out, fs⟩ count :=
    ⟨call, _, run, pc.trans (by rw [BitVec.add_assoc]; rfl), text, ex, rsp, addr, size,
      reply, returned, rfl, .refl⟩
  refine ⟨rs, flags, out, via, ?_, cur, (held 5 (by decide)).trans saved,
    (held 12 (by decide)).trans obj, (held 3 (by decide)).trans len,
    (held 13 (by decide)).trans src, ?_⟩
  · refine StackItems.restrictFresh (StackItems.extendFresh fresh (runtime.2 _ _ via)) ?_
    intro a ha
    rcases ha with prev | slot
    · rcases lt_or_ge (a - (sp - 24)).toNat 16 with inside | outside
      · exact .inr inside
      exact .inl (.inl ⟨prev, outside⟩)
    exact .inl (.inr slot)
  intro a k region safe gap
  rw [keep.read region, state, safe.read_store, cleared]
  rw [show sp + 752#64 = sp + 736#64 + word 16 by rw [BitVec.add_assoc]; rfl,
    show sp + 744#64 = sp + 736#64 + word 8 by rw [BitVec.add_assoc]; rfl,
    (gap.storeField 16 8 (by decide)).read_store,
    (gap.storeField 8 8 (by decide)).read_store]
  simpa using (gap.storeField 0 8 (by decide)).read_store m 0

end BtcLean.Impl.ISA.X86.Eval.Dup
