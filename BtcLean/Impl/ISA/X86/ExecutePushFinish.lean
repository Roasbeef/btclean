import BtcLean.Impl.ISA.X86.ExecutePushData

/-!
  # Completing the locking script after x86-64 data pushes

  The ignored result of DropN leaves Step at its script transition.
  Step resets its counters, returns done with a nil error, and the
  execution loop calls the final stack check.

  Checked claims:
  * The condition entry retains precisely the final engine update and call link.
  * The four engine stores and the link store leave the top item intact.
  * The final condition check receives the original engine with both
    scripts complete and the clean-stack policy disabled.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

open BtcLean.Impl.ISA.RV64.Execute (finishedScript resetCounters)

/-- The linked final check has the completed engine, the top item,
the outer links and the true final flag. -/
def PushCondition (live : Word → Prop) (m : Memory)
    (old fs vm main bp ra g buf len capacity : Word) (d : Nat) (t : State) : Prop :=
  t.pc = btcdAMD64CheckErrorConditionBase ∧ t.regs 4 = child old + 376 ∧
  t.regs 5 = child old + 400 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧
  t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = vm ∧ t.regs 3 = 1 ∧
  Outer t.mem (child old) bp ra ∧ PushData live m old vm main buf len capacity 2 d t.mem

private theorem finishData
    (data : PushData live m old vm main buf len capacity 1 d heap)
    (saved : SavedCalls heap (child old) vm bp ra)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (item : DisjointRead (StackPush.slot main d) 24 (child old) 440)
    (obj : DisjointRead (StackPush.slot main d) 24 vm 440)
    (free : StackClear live old) :
    let out := checkCall (completedStep heap vm) (child old)
    Outer out (child old) bp ra ∧ PushData live m old vm main buf len capacity 2 d out := by
  have stores := completedStep_framed heap vm
  obtain ⟨a, b, c, e, _⟩ := saved.engine (separate clear) stores
  have slot := (separate clear).storeField 376 8 (by decide)
  have keep (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :
      readLE (checkCall (completedStep heap vm) (child old)) (vm + off) n =
      readLE (completedStep heap vm) (vm + off) n :=
    DisjointRead.read_store (by simpa using slot.field off.toNat n fits) _ _
  have slice := item.flip.storeField 376 8 (by decide)
  have same (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE (checkCall (completedStep heap vm) (child old)) (StackPush.slot main d + off) 8 =
      readLE heap (StackPush.slot main d + off) 8 :=
    (DisjointRead.read_store (by simpa using slice.field off.toNat 8 fits) _ _).trans
      (stores _ _ (by simpa using obj.flip.field off.toNat 8 fits))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [Outer, checkCall, DisjointRead.read_field, Scan.read_eight]
    exact ⟨a, b, c, e, trivial⟩
  · simp (disch := decide) only [Plain, keep]
    exact data.plain.finished
  · simp (disch := decide) only [CleanOff, keep]
    simp (disch := decide) only [completedStep, finishedScript, resetCounters,
      DisjointRead.read_field]
    exact data.clean
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, keep]
    simp (disch := decide) only [completedStep, finishedScript, resetCounters,
      DisjointRead.read_field]
    simpa only [SliceAt, BitVec.add_assoc] using data.header
  · simp (disch := decide) only [SliceAt, same]
    exact data.item
  intro a n alive outside
  have sep := (separate (free a n alive outside)).storeField 376 8 (by decide)
  exact (sep.read_store _ _).trans (engine.preserved data.kept stores a n alive outside)

/-- The condition entry retains precisely the final engine update and call link. -/
theorem PushData.finishExact
    (data : PushData live m old vm main buf len capacity 1 d t.mem)
    (saved : SavedCalls t.mem (child old) vm bp ra)
    (req : Dropped protect heap (child old) fs (r 14) t)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (item : DisjointRead (StackPush.slot main d) 24 (child old) 440)
    (obj : DisjointRead (StackPush.slot main d) 24 vm 440) :
    CheckedArrives p t (fun v =>
      v.mem = checkCall (completedStep t.mem vm) (child old) ∧
      PushCondition live m old fs vm main bp ra (r 14) buf len capacity d v) := by
  have final := finishData data saved engine clear item obj free
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, _⟩ := req
  dsimp only at addr top thread seg lo hi data saved final ⊢
  subst pc tls
  have method := images.method.after data.kept
  have frame := region ctx.access.layout.read env.read
  have receiver := (saved.engine (separate clear) (completedStep_framed out vm)).2.2.2.2.1
  obtain ⟨_, _, _, _, _, link, base, recv⟩ := saved
  obtain ⟨_, ⟨pc, regs, fl, mem, tls⟩, path, _, last, dest, stack, bp', tg, segment,
      l, u, same, done, nil, _⟩ :=
    resumeStep (f := flags) (fs := fs) method.1 method.2.1 (engine.apart method.2.2.1)
      frame engine.1.2.1 engine.2.1 (separate clear) top recv data.plain base link
  dsimp only at dest stack bp' tg segment l u same done nil
  subst pc tls mem
  have stores := completedStep_framed out vm
  have loop := images.loop.after (engine.preserved data.kept stores)
  obtain ⟨_, v, run, target, rsp, base', tg', seg', l', u', ptr, flag, result⟩ :=
    conditionCall (fs := fs) (f := fl) loop.1 loop.2.1 frame
      (region ctx.access.layout.write env.write) stack receiver done nil
  exact ⟨by dsimp only; decide, v, (path.tail last).trans run, result, target, rsp,
    base'.trans bp',
    tg'.trans (tg.trans thread), seg', l'.trans (l.trans lo), u'.trans (u.trans hi), ptr, flag,
    result.symm ▸ final⟩

/-- On a plain second script, Step ignores the converted DropN
error, returns done, and the loop calls CheckErrorCondition. -/
theorem PushData.finish
    (data : PushData live m old vm main buf len capacity 1 d t.mem)
    (saved : SavedCalls t.mem (child old) vm bp ra)
    (req : Dropped protect heap (child old) fs (r 14) t)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (item : DisjointRead (StackPush.slot main d) 24 (child old) 440)
    (obj : DisjointRead (StackPush.slot main d) 24 vm 440) :
    CheckedArrives p t (PushCondition live m old fs vm main bp ra (r 14) buf len capacity d) := by
  obtain ⟨valid, v, run, _, cond⟩ :=
    data.finishExact saved req engine env images ctx clear free item obj
  exact ⟨valid, v, run, cond⟩

end BtcLean.Impl.ISA.X86.Execute
