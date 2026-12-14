import BtcLean.Impl.ISA.X86.ExecuteNopReturn

/-!
  # The script boundary after OP_NOP on x86-64

  Step increments the opcode index and calls DropN with count zero.
  The checked continuation receives the boxed error from the
  specified conversion helper.

  Checked claims:
  * OP_0 OP_NOP reaches the second index write and the DropN call.
  * For any final index the conversion preserves live reads outside
    the updated index and the call frame.
  * After the conversion of error 28 the nil item and caller slots
    remain available for the script completion and truth test.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap out : Memory}
  {r : Nat → Word} {old sp fs vm pair script cap main alt bp ra g : Word}
  {s t start : State} {f : Flags} {pk : List UInt8} {respond : State → Option State}

/-- The stack limit passes and the completed tokenizer makes Step
write index two before calling DropN with count zero. -/
theorem AfterNop.drop (req : AfterNop live m old fs vm main (r 5) ra (r 14) t)
    (engine : Allocated p live old vm 440) (env : Setup p live old m)
    (images : Images p live old m) (ctx : Parsing p live m old (r 14) (r 0) [0, 97]) :
    CheckedArrives p t (DropAt t.mem (child old) fs vm (r 14) 2) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, nil, _, data, _, idx, err, cursor, len,
    depth, alt⟩ := req
  dsimp only at addr top base thread seg lo hi nil data idx err cursor len depth alt ⊢
  subst pc tls
  have layout := ctx.access.layout
  have method := images.method.after data.2.2.2.2
  have one : readLE out (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc] using data.2.2.1.2.1
  have saved := data.1.2.2.2.2.2.2.2
  obtain ⟨initial, ⟨pc, a, fl, heap, tls⟩, run, ready, stack, bp, g, segment, l, u,
    receiver, same⟩ :=
    stackLimit (f := flags) (fs := fs) method.1 method.2.1 (region layout.read env.read)
      engine.1.2.1 top nil saved one alt
  dsimp only at ready stack bp g segment l u receiver same
  subst pc heap tls
  obtain ⟨_, v, path, done⟩ :=
    terminalDone (f := fl) (fs := fs) method.1 method.2.1 (engine.apart method.2.2.1)
      engine.1.2.1 engine.2.1 (region layout.write env.write) stack (bp.trans base)
      (l.trans lo) (u.trans hi) receiver idx err cursor len depth alt
  rw [g, thread] at done
  exact ⟨initial, v, run.trans path, done⟩

/-- The linked DropN call on the empty alternate stack converts
error 28 and preserves the caller chain and the nil stack item. -/
def NopDropped (p : Permissions) (live protect : Word → Prop) (respond : State → Option State)
    (m : Memory) (old fs vm main bp ra g : Word) (start : State) : Prop :=
    ∃ u heap, ViaConversion p protect respond (btcdAMD64DropNBase + 76)
        28 0xad7d6f 46 start u ∧
      Dropped protect heap (child old) fs g u ∧
      StepData live m old vm main bp ra 0 0 0 1 u.mem

/-- At a terminal opcode index, DropN converts error 28 and keeps
all protected reads outside the call frame and index unchanged. -/
theorem DropAt.afterLive {v : State} {next : Word} {current : Memory}
    (call : DropAt current (child old) fs vm (r 14) next v)
    (path : CheckedTrace p start v)
    (data : Preserved live old 296 m current)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 14) (r 0) pk)
    (drop : DropImages p live old m) (regions : DropLive live protect old vm main)
    (free : StackClear live old) (runtime : Runtime p respond protect start) :
    ∃ u, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 start u ∧
      Dropped protect (beforeDropAt current (child old) vm next) (child old) fs (r 14) u ∧
      ∀ a n, Span protect a n → DisjointRead (child old) 152 a n →
        DisjointRead (vm + 160) 8 a n → readLE u.mem a n = readLE current a n := by
  have kept : Preserved live old 296 m (beforeDropAt current (child old) vm next) := by
    intro a k span gap
    have slot := (separate (free a k span gap)).storeField 120 8 (by decide)
    have idx := (engine.apart span).storeField 160 8 (by decide)
    exact (slot.read_store _ _).trans ((idx.read_store _ _).trans (data _ _ span gap))
  obtain ⟨u, via, dropped⟩ := call.run path kept env drop ctx free regions.original
    regions.link runtime
  refine ⟨u, via, dropped, ?_⟩
  intro a n alive gap idx
  have low : DisjointRead (child old) 120 a n := fun i hi => le_trans (by decide) (gap i hi)
  exact (dropped.preserved _ _ alive low).trans
    (((gap.storeField 120 8 (by decide)).read_store _ _).trans (idx.read_store _ _))

/-- At a terminal opcode index, DropN converts error 28 and keeps
all protected reads outside the call frame and index unchanged. -/
theorem DropAt.afterItem {buf len capacity : Word} {v : State} {next : Word} {current : Memory}
    (call : DropAt current (child old) fs vm (r 14) next v)
    (path : CheckedTrace p start v)
    (data : StepData live m old vm main (r 5) ra buf len capacity 1 current)
    (success : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 14) (r 0) pk)
    (drop : DropImages p live old m) (regions : DropLive live protect old vm main)
    (free : StackClear live old) (runtime : Runtime p respond protect start) :
    ∃ u, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 start u ∧
      Dropped protect (beforeDropAt current (child old) vm next) (child old) fs (r 14) u ∧
      ∀ a n, Span protect a n → DisjointRead (child old) 152 a n →
        DisjointRead (vm + 160) 8 a n → readLE u.mem a n = readLE current a n := by
  exact call.afterLive path data.2.2.2.2 (returnedFrame success).engine env ctx drop
    regions free runtime

/-- The DropN call after a counted OP_NOP converts error 28 and
leaves the data needed by the condition check intact. -/
theorem DropAt.afterNops {v : State} {next : Word} {current : Memory}
    (call : DropAt current (child old) fs vm (r 14) next v)
    (path : CheckedTrace p start v) (data : StepData live m old vm main (r 5) ra 0 0 0 1 current)
    (success : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 14) (r 0) pk)
    (drop : DropImages p live old m) (regions : DropLive live protect old vm main)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440) (runtime : Runtime p respond protect start) :
    NopDropped p live protect respond m old fs vm main (r 5) ra (r 14) start := by
  obtain ⟨u, via, dropped, keep⟩ :=
    call.afterItem path data success env ctx drop regions free runtime
  exact ⟨u, _, via, dropped, data.throughNop regions free clear item (itemEngine success)
    (fun _ _ alive => (returnedFrame success).engine.apart alive)
    (fun a k alive gap idx _ => keep a k alive gap idx)⟩

/-- The first external helper during Execute boxes error 28. The
nil stack item and the saved caller chain survive the call. -/
theorem zeroNopDropped (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) [0, 97])
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (item : DisjointRead main 24 (child old) 440)
    (drop : DropImages p live old m) (regions : DropLive live protect old vm main)
    (size : r 3 = 2) (ra : Word) (runtime : Runtime p respond protect (invoke s ra)) :
    ∃ u heap, ViaConversion p protect respond (btcdAMD64DropNBase + 76)
        28 0xad7d6f 46 (invoke s ra) u ∧
      Dropped protect heap (child old) fs (r 14) u ∧
      StepData live m old vm main (r 5) ra 0 0 0 1 u.mem := by
  obtain ⟨_, t, path, req⟩ :=
    zeroNop ret env images ctx code stack free apart item regions size ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have engine := (returnedFrame success).engine
  obtain ⟨_, v, run, call⟩ := req.drop engine env images ctx
  have ⟨_, _, _, _, _, _, _, _, _, data, _⟩ := req
  exact call.afterNops (path.trans run) data success env ctx drop regions free clear item runtime

end BtcLean.Impl.ISA.X86.Execute
