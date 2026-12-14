import BtcLean.Impl.ISA.X86.ExecuteNopReturn

/-!
  # One counted OP_NOP in the x86-64 Step loop

  The loop enters with a successful tokenizer return and one
  item on the main stack. Counting OP_NOP and dispatching its
  handler leave all the tokenizer fields needed by the next Step
  intact. The engine saves the opcode index after the stack check.

  Checked claims:
  * The first OP_NOP after OP_0 starts at operation count zero.
  * For a count below 201 the linked handler returns nil and Step
    passes its stack check with the incremented count. The slice
    stays intact and bytes outside the stack and engine survive.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory}
  {r : Nat → Word} {old sp fs vm pair script cap main alt bp ra g : Word}
  {s t : State} {f : Flags} {pk : List UInt8} {respond : State → Option State}
  {n k : Nat}

/-- The instruction sequence preserves every read outside the
engine and the stack space reserved for Step and its callees. -/
def NopPreserved (old vm : Word) (m out : Memory) : Prop :=
  ∀ a n, DisjointRead (child old) 440 a n → DisjointRead vm 440 a n →
    readLE out a n = readLE m a n

/-- After k counted operations, Next has returned the OP_NOP at
position k + 1. Step still has the original item and caller links. -/
def NopTokenFor (buf len capacity : Word) (live : Word → Prop) (m : Memory)
    (old fs vm main bp ra g ptr : Word)
    (pk : List UInt8) (k : Nat) (t : State) : Prop :=
  (∃ heap, TokenAt heap (child old) fs vm g ptr pk (k + 1) 97 t) ∧
    StepData live m old vm main bp ra buf len capacity 1 t.mem ∧
    readLE t.mem (vm + 160) 8 = word (k + 1) ∧ NopContextAt t.mem vm k

/-- The k-th OP_NOP has passed the stack check. The engine records
k counted operations and the tokenizer has consumed k + 1 bytes. -/
def NopCheckedFor (buf len capacity : Word) (live : Word → Prop) (m : Memory)
    (old fs vm main bp ra g ptr : Word)
    (pk : List UInt8) (k : Nat) (t : State) : Prop :=
  t.pc = btcdAMD64EngineStepBase + 376 ∧ t.regs 4 = child old + 128 ∧
    t.regs 5 = child old + 368 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧
    t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = vm ∧
    StepData live m old vm main bp ra buf len capacity 1 t.mem ∧
    readLE t.mem (vm + 160) 8 = word k ∧ NopContextAt t.mem vm k ∧
    readLE t.mem (vm + 248) 8 = 0 ∧ ScriptView t.mem (vm + 176) ptr pk (k + 1)

/-- After OP_0, Next returns OP_NOP with the nil slice intact. -/
def NopToken (live : Word → Prop) (m : Memory) (old fs vm main bp ra g ptr : Word)
    (pk : List UInt8) (k : Nat) (t : State) : Prop :=
  NopTokenFor 0 0 0 live m old fs vm main bp ra g ptr pk k t

/-- The counted OP_NOP after OP_0 has passed the stack check. -/
def NopChecked (live : Word → Prop) (m : Memory) (old fs vm main bp ra g ptr : Word)
    (pk : List UInt8) (k : Nat) (t : State) : Prop :=
  NopCheckedFor 0 0 0 live m old fs vm main bp ra g ptr pk k t

/-- When the locking script starts with OP_0 OP_NOP, the first
OP_NOP is ready for dispatch and no operation has been counted. -/
theorem firstNop (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (item : DisjointRead main 24 (child old) 440)
    (size : r 3 = word pk.length) (more : 1 < pk.length) (limit : pk.length ≤ 10000)
    (zero : pk[0]'(by omega) = 0) (nop : pk[1] = 97) (ra : Word) :
    CheckedArrives p (invoke s ra) (NopToken live m old fs vm main (r 5) ra (r 14) (r 0) pk 0) := by
  obtain ⟨initial, t, path, token, data, _, idx, _⟩ :=
    secondAfterZero ret env images ctx code stack free apart item size more limit zero ra
  rw [nop] at token
  refine ⟨initial, t, path, ⟨_, token⟩, data, idx, ?_⟩
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, _, _, _, _, _, _, _, mem, _⟩ := token
  rw [mem]
  exact nopContext success clear ra

variable {buf len capacity : Word}

/-- A valid count lets the linked OP_NOP handler return to Step.
The main stack still contains only the original element, so
the depth check passes. -/
theorem NopTokenFor.run
    (req : NopTokenFor buf len capacity live m old fs vm main (r 5) ra (r 14) (r 0) pk k t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440)
    (regions : DropLive live protect old vm main) (bound : k < 201) :
    CheckedArrives p t (fun u =>
      NopCheckedFor buf len capacity live m old fs vm main (r 5) ra (r 14) (r 0) pk (k + 1) u ∧
        NopPreserved old vm t.mem u.mem) := by
  obtain ⟨⟨heap, token⟩, data, idx, context⟩ := req
  have engine := (returnedFrame h).engine
  have keep := data.2.2.2.2
  have method := images.method.after keep
  have read := region ctx.access.layout.read env.read
  obtain ⟨initial, v, call, op⟩ :=
    token.call data.1.2.2.2.2.2.2.2 method.1 method.2.1 read
      (region ctx.access.layout.write env.write) engine.1.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, view, _, _, _, _, _, _, nil⟩ := token
  obtain ⟨_, w, path, handler⟩ :=
    op.nopAt bound engine env ctx code free clear keep data.2.1.2.2.2.2 context
  obtain ⟨_, ⟨pc, rs, flags, out, tls⟩, trace, _, last, dest, top, bp, g, seg, lo, hi,
      err, _, mem⟩ := handler.nopAt engine code free clear keep read
  dsimp only at dest top bp g seg lo hi err mem
  subst pc out tls
  let next := nopOutputAt t.mem (child old) vm (k + 1)
  have result := data.throughNopItem (out := next) regions free clear item (itemEngine h)
    (fun _ _ alive => engine.apart alive) (fun _ _ _ gap _ count => nopOutputAt_read _ gap count _)
  have same (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (count : ∀ j : Fin n, 8 ≤ (off + BitVec.ofNat 64 j.val - 376).toNat) :
      readLE next (vm + off) n = readLE t.mem (vm + off) n := by
    have gap := (separate clear).field off.toNat n fits
    simp only [BitVec.ofNat_toNat] at gap
    exact nopOutputAt_read _ (fun i hi => le_trans (by decide) (gap i hi))
      (DisjointRead.atOffsets vm count) _
  have alt := (same _ _ (by decide) (by decide)).trans context.2.2.1
  have one : readLE next (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc] using result.2.2.1.2.1
  have code' := images.method.after result.2.2.2.2
  obtain ⟨_, u, check, addr, stack, base, thread, segment, low, high, ptr, memory⟩ :=
    stackLimit (f := flags) (fs := fs) code'.1 code'.2.1 read engine.1.2.1
      top err result.1.2.2.2.2.2.2.2 one alt
  refine ⟨initial, u, call.trans (path.trans ((trace.tail last).trans check)),
    ⟨addr, stack, base.trans bp, thread.trans g, segment, low.trans lo, high.trans hi, ptr, ?_⟩, ?_⟩
  case refine_2 =>
    rw [memory]
    intro a n stk obj
    exact nopOutputAt_read _ (fun i hi => le_trans (by decide) (stk i hi))
      (obj.storeField 376 8 (by decide)) _
  rw [memory]
  rw [BitVec.add_assoc] at nil
  refine ⟨result, (same _ _ (by decide) (by decide)).trans idx,
    ⟨(nopOutputAt_links _ (separate clear) t.mem).1, (same _ _ (by decide) (by decide)).trans
      context.2.1, alt, (same _ _ (by decide) (by decide)).trans context.2.2.2⟩,
    (same _ _ (by decide) (by decide)).trans nil,
    ⟨(same _ _ (by decide) (by decide)).trans view.basePtr, ?_, ?_, ctx.afterBytes result.2.2.2.2⟩⟩
  · rw [BitVec.add_assoc, same _ _ (by decide) (by decide), ← BitVec.add_assoc]
    exact view.size
  rw [BitVec.add_assoc, same _ _ (by decide) (by decide), ← BitVec.add_assoc]
  exact view.cursor

/-- A valid count lets the linked OP_NOP handler return to Step.
The main stack still contains only the original empty element, so
the depth check passes. -/
theorem NopToken.run (req : NopToken live m old fs vm main (r 5) ra (r 14) (r 0) pk k t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440)
    (regions : DropLive live protect old vm main) (bound : k < 201) :
    CheckedArrives p t (NopChecked live m old fs vm main (r 5) ra (r 14) (r 0) pk (k + 1)) := by
  obtain ⟨initial, u, path, result, _⟩ :=
    NopTokenFor.run req h env images ctx code free clear item regions bound
  exact ⟨initial, u, path, result⟩

end BtcLean.Impl.ISA.X86.Execute
