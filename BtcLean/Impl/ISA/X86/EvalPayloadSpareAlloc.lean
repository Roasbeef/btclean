import BtcLean.Impl.ISA.X86.EvalPayloadSpareInputs

/-!
  # Allocating one payload in an existing x86-64 stack array

  The capacity test compares the two real end pointers. The only writes
  before the allocator response clear the vacant slot and push the link.

  Checked claims:
  * The control path reaches the pinned allocator with the exact byte count.
  * The response restores the frame and supplies separate payload storage.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open StackCopy (DataAllocation)
open Numeric (handler)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m out : Memory} {f : Flags} {r regs : Nat → Word}
  {bias fn sp fs buf array elt stack a : Word} {bytes : List UInt8} {d count cap k : Nat}
  {s : State} {response : State → Option State}

/-- The fast push handler begins at offset 1094 of the linked symbol. -/
abbrev spareBase (bias : Word) := bias + coreAMD64EvalScriptBase + 1094

/-- The slot being initialized is the first position after the old elements. -/
abbrev spareSlot (array : Word) (d : Nat) := array + word (24 * d)

/-- Before publication only the link and insertion slot may change among live bytes. -/
def SpareKept (live : Word → Prop) (sp elt : Word) (m out : Memory) : Prop :=
  ∀ a j, Span live a j → DisjointRead (sp - 8) 8 a j → DisjointRead elt 24 a j →
    readLE out a j = readLE m a j

/-- The fast path uses the live portion of EvalScript beginning at the dispatch. -/
theorem SpareInputs.handler (env : SpareInputs p live m bias sp stack array buf d count cap bytes) :
    Mapped (spareBase bias) handler m ∧
    UserSpan p.executable (spareBase bias) handler.size ∧
    Span (spareLive live array count) (spareBase bias) handler.size := by
  have fits : 1094 + 1190 ≤ coreAMD64EvalScript.size := by decide +kernel
  rw [Numeric.handler_eq]
  exact ⟨region_mapped env.image 1094 1190, region_span env.exec fits,
    (region_span env.text fits).mono (fun _ h => .inl h)⟩

private theorem distinct (env : SpareInputs p live m bias sp stack array buf d count cap bytes) :
    spareSlot array d ≠ array + word (24 * count) := by
  have small (j : Nat) (bound : j ≤ count) :
      (array + word (24 * j) - array).toNat = 24 * j := by
    rw [BitVec.add_comm array, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    have upper : 24 * count < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) env.storage.2.2.2.1
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 24 bound) upper)
  intro hit
  exact (Nat.ne_of_lt env.room) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24)
    ((small d env.room.le).symm.trans
      ((congrArg (fun x => (x - array).toNat) hit).trans (small count le_rfl))))

private theorem allocPC (bias : Word) :
    spareBase bias + 2972794 = bias + coreAMD64OperatorNewBase := by
  rw [spareBase, BitVec.add_assoc, BitVec.add_assoc]
  rfl

/-- From a reached in-place branch the allocator returns at offset 1824,
with the caller's pointer, byte count and earlier live reads intact. -/
theorem spareAcquire (env : SpareInputs p live m bias sp stack array buf d count cap bytes)
    (runtime : SpareRuntime p live response bias fn sp array count bytes.length m s)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (path : CheckedTrace p s ⟨spareBase bias + 627, r, f, m, fs⟩) :
    let owned := spareLive live array count
    let elt := spareSlot array d
    ∃ (rs : Nat → Word) (flags : Flags) (out : Memory),
      Numeric.ViaNew p owned response (bias + coreAMD64OperatorNewBase) (spareBase bias + 730)
        (sp - 8) (word bytes.length) (rs 0) s ⟨spareBase bias + 730, rs, flags, out, fs⟩ ∧
      DataAllocation owned p (rs 0) bytes.length ∧
      SpareSaved rs sp elt (r 12) bytes.length ∧ rs 4 = sp ∧ SpareKept owned sp elt m out := by
  have low : (spareBase bias + 2972794).toNat < 2 ^ 47 := by
    rw [allocPC, ← BitVec.add_zero (bias + coreAMD64OperatorNewBase)]
    exact (env.newExec.2 0 (by decide +kernel)).1
  have stop := env.reader.1.2.1
  rw [BitVec.add_assoc] at stop
  obtain ⟨_, call, run, site, seg, rsp, saved, addr, size, len, obj, state⟩ :=
    spareRequest (fs := fs) (f := f) env.handler.1 top bp env.frame.1 env.link.2.1
      env.minimal env.arg env.object.1 env.head (distinct env) env.slot.1
      env.reader.1.1 stop env.size.1 env.size.2.1 low env.handler.2.1
  rw [allocPC] at site
  have text : Mapped call.pc coreAMD64OperatorNew call.mem := by
    rw [site]
    exact Eval.preserve run env.alloc env.newExec
  have ex : UserSpan p.executable call.pc coreAMD64OperatorNew.size := by
    rw [site]
    exact env.newExec
  have link : readLE call.mem (sp - 8) 8 = spareBase bias + 730 := by
    rw [state]
    exact Scan.read_eight ..
  have target : call.pc = bias + coreAMD64StackCopyBase + 0x33d460 := by
    rw [site, BitVec.add_assoc]
    rfl
  obtain ⟨⟨pc, regs, flags, out, tls⟩, reply, resume, fresh⟩ :=
    runtime.1 call (path.trans run) target text ex rsp env.link.2.2.2 link size
  obtain ⟨back, cur, thread, keepRegs, keep⟩ := id resume
  dsimp only at back cur thread keepRegs keep fresh
  rw [rsp, link] at back
  rw [rsp, BitVec.sub_add_cancel] at cur
  rw [seg] at thread
  subst pc tls
  refine ⟨regs, flags, out, ⟨call, _, path.trans run, site, text, ex, rsp, link, size,
    reply, resume, rfl, .refl⟩, fresh, ?_, cur, ?_⟩
  · simp (disch := decide) only [SpareSaved, keepRegs]
    exact ⟨saved, addr, obj, len⟩
  · have outside : Framed m (StackCopy.cleared m (spareSlot array d)) (spareSlot array d) 24 := by
      unfold StackCopy.cleared
      iterate 3 apply Framed.write (by decide)
      exact fun _ _ _ => rfl
    intro a k span safe gap
    rw [keep.read span, state, safe.read_store]
    exact outside _ _ gap

end BtcLean.Impl.ISA.X86.Eval.Payload
