import BtcLean.Impl.ISA.X86.ExecuteFalse

/-!
  # Copying the final x86-64 Script error

  The second conversion uses the same three-word copy contract
  as the first. The final check supplies its own link and the code
  for ErrEvalFalse. Only the saved caller words and engine have to
  remain live in addition to the original inputs outside the frame.

  Checked claims:
  * The linked conversion call supplies code 10 with the correct
    message pointer and length.
  * The returned copy retains all three words, the post-pop
    stack depth and the original chain of caller slots.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Tokenizer (Keeps)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory}
  {old sp fs vm bp ra g : Word} {t : State} {respond : State → Option State}

/-- Live ranges required for the final conversion and returns. -/
structure RejectLive (live protect : Word → Prop) (old vm : Word) : Prop where
  /-- The original inputs and images outside the constructor frame remain live. -/
  outside : ∀ a n, Span live a n → DisjointRead old 296 a n → Span protect a n
  /-- The three base pointers and caller links lie in these upper slots. -/
  stack : Span protect (child old + 368) 72
  /-- The engine's post-pop main stack depth remains available. -/
  engine : Span protect vm 440

/-- The error copy preserves the caller links and depth d. -/
def FalseCopyAt (live : Word → Prop) (m : Memory) (old fs vm bp ra g : Word)
    (d : Nat) (t : State) : Prop :=
  t.pc = btcdAMD64CheckErrorConditionBase + 381 ∧ t.regs 4 = child old + 328 ∧
  t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 ≠ 0 ∧ Spend.ErrorAt t.mem (t.regs 0) 10 0xad607b 44 ∧
  readLE t.mem (child old + 368) 8 = child old + 400 ∧ Outer t.mem (child old) bp ra ∧
  readLE t.mem (vm + 296) 8 = word d ∧ Preserved live old 296 m t.mem

/-- The returned pointer names a copy of error 10 and the caller
links still name the actual loop, wrapper and caller continuations. -/
def FalseCopy (live : Word → Prop) (m : Memory) (old fs vm bp ra g : Word) (t : State) : Prop :=
  FalseCopyAt live m old fs vm bp ra g 0 t

/-- The error stores and conversion leave the three links and
base pointers used by the epilogues untouched. -/
theorem falseLinks (saved : readLE m (sp + 368) 8 = sp + 400) (outer : Outer m sp bp ra)
    (keep : Keeps protect (falseStores m sp) heap) (stack : Span protect (sp + 368) 72) :
    readLE heap (sp + 368) 8 = sp + 400 ∧ Outer heap sp bp ra := by
  have slot (off : Nat) (fits : off + 8 ≤ 72) := keep.read (stack.field off 8 fits)
  simp only [BitVec.add_assoc] at slot
  have fields : readLE (falseStores m sp) (sp + 368) 8 = sp + 400 ∧
      Outer (falseStores m sp) sp bp ra := by
    simp (disch := decide) only [Outer, falseStores, DisjointRead.read_field]
    exact ⟨saved, outer⟩
  obtain ⟨a, b, c, d, e, f⟩ := fields
  exact ⟨(slot 0 (by decide)).trans a, (slot 64 (by decide)).trans b,
    (slot 56 (by decide)).trans c, (slot 40 (by decide)).trans d,
    (slot 32 (by decide)).trans e, (slot 8 (by decide)).trans f⟩

/-- After a false pop at remaining depth d, the final conversion
returns a copy of error 10 while preserving d and all live links. -/
theorem ObservedAt.box {d : Nat} (obs : ObservedAt live m old fs vm bp ra g 0 d t)
    (checks : CheckImages p live old m) (drop : DropImages p live old m)
    (read : UserSpan p.readable (child old) 440) (write : UserSpan p.writable (child old) 440)
    (free : StackClear live old) (clear : Clear old vm 440)
    (regions : RejectLive live protect old vm) (runtime : Runtime p respond protect t) :
    ∃ u, ViaConversion p protect respond (btcdAMD64CheckErrorConditionBase + 381)
      10 0xad607b 44 t u ∧ FalseCopyAt live m old fs vm bp ra g d u := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, no, nil, _, depth, saved, outer, kept⟩ := obs
  dsimp only at addr top thread seg lo hi no nil depth saved outer kept
  subst pc tls
  have image := checks.check.after kept
  have safe := separate (free _ _ image.2.2.1 image.2.2.2)
  obtain ⟨_, call, run, pc, stack, tg, segment, l, h, ty, arg, mem⟩ :=
    requestFalse (f := flags) (fs := fs) image.1 image.2.1 safe write top lo hi no nil
  have stores := falseStores_framed out (child old)
  have preservation : Preserved live old 296 m call.mem := by
    intro a n alive outside
    rw [mem]
    exact (stores _ _ (separate (free a n alive outside))).trans (kept a n alive outside)
  have box := drop.convert.after preservation
  obtain ⟨link, fields⟩ := falseStores_fields out (child old)
  rw [← mem, ← stack] at link
  rw [← mem, ← arg] at fields
  obtain ⟨u, path, dest, rsp, thread', fs', low, high, keep, nz, err⟩ :=
    convert runtime run pc box.1 box.2.1 link (by rw [stack]; exact Spend.xSlot read (by decide))
      l h ty (by rw [arg]; exact Spend.xSlot read (by decide)) fields
  rw [stack, BitVec.add_assoc] at rsp
  have links := keep
  rw [mem] at links
  obtain ⟨base, callers⟩ := falseLinks saved outer links regions.stack
  refine ⟨u, path, dest, rsp, thread'.trans (tg.trans thread), fs'.trans segment,
    low, high, nz, err, base, callers, ?_, ?_⟩
  · have liveDepth : Span protect (vm + 296) 8 := regions.engine.field 296 8 (by decide)
    rw [keep.read liveDepth, mem]
    exact (stores _ _ ((separate clear).field 296 8 (by decide))).trans depth
  intro a n alive outside
  exact (keep.read (regions.outside a n alive outside)).trans (preservation a n alive outside)

/-- With the observed false bit the checked instructions construct
error 10. The copy contract supplies the nonzero pointer that the
condition epilogue returns as the interface data. -/
theorem Observed.box (obs : Observed live m old fs vm bp ra g 0 t)
    (checks : CheckImages p live old m) (drop : DropImages p live old m)
    (read : UserSpan p.readable (child old) 440) (write : UserSpan p.writable (child old) 440)
    (free : StackClear live old) (clear : Clear old vm 440)
    (regions : RejectLive live protect old vm) (runtime : Runtime p respond protect t) :
    ∃ u, ViaConversion p protect respond (btcdAMD64CheckErrorConditionBase + 381)
      10 0xad607b 44 t u ∧ FalseCopy live m old fs vm bp ra g u := by
  exact ObservedAt.box (d := 0) obs checks drop read write free clear regions runtime

end BtcLean.Impl.ISA.X86.Execute
