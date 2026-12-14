import BtcLean.Impl.ISA.X86.ExecuteOverFrame

/-!
  # Returning the operation count error through x86-64 Execute

  After the single conversion, the opcode method, Step and the loop
  forward the nonnil error interface. The final RET belongs to the
  public method, with the frame and caller link from the original call.

  Checked claims:
  * The runtime receives the linked code-15 error header.
  * The copied error and engine count survive all four returns.
  * Execute returns the observed nonnil interface to its caller.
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

/-- The public method returns the copied error with count 202.
The verdict is the nil test on the returned interface. -/
def OverRejected (live : Word → Prop) (m : Memory) (old fs vm bp ra g : Word)
    (verdict : Bool) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 4 = old + 208 ∧ t.regs 5 = bp ∧ t.regs 14 = g ∧
  t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 ≠ 0 ∧
  Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
  Spend.ErrorAt t.mem (t.regs 3) 15 0xacd11f 35 ∧ OverFields t.mem vm ∧
  Preserved live old 296 m t.mem ∧ (t.regs 0 == 0) = verdict

/-- After the opcode return, Step and its two callers pass the
same copied error interface through three checked returns. -/
theorem OverBack.finish {buf len capacity : Word}
    (back : OverBack protect heap (child old) fs g t)
    (data : StepData live m old vm main bp ra buf len capacity 1 t.mem)
    (fields : OverFields t.mem vm)
    (images : Images p live old m) (read : UserSpan p.readable (child old) 440)
    (canonical : ra.toNat < 2 ^ 47) :
    Returns p t (OverRejected live m old fs vm bp ra g false) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, table, nz, itab, err, _⟩ := back
  have kept := data.2.2.2.2
  have links := data.1
  dsimp only at addr top thread seg lo hi table nz itab err kept links fields
  subst pc tls
  have method := images.method.after kept
  have loop := images.loop.after kept
  have wrapper := images.wrapper.after kept
  obtain ⟨caller, original, outer, base, _, inner, saved, _⟩ := links
  obtain ⟨_, ⟨pc, a, fl, heap, tls⟩, call, _, ret, dest, stack, _, tg, seg, l, h,
    mem, typ, value⟩ :=
    leaveFailedStep (f := flags) (fs := fs) method.1 method.2.1 read table top saved inner
  dsimp only at dest stack tg seg l h mem typ value
  subst pc heap tls
  obtain ⟨_, ⟨pc, b, fl', heap, tls⟩, run, _, last, target, sp', _, g', seg, l', h',
    same, tab, obj⟩ :=
    leaveFailedLoop (f := fl) (fs := fs) loop.1 loop.2.1 read (typ.trans table) stack base outer
  dsimp only at target sp' g' seg l' h' same tab obj
  subst pc heap tls
  obtain ⟨before, u, tail, decoded, finalStep, pc, rsp, bp', goroutine, segment, low, high,
    endMem, forward, result⟩ :=
    leaveWrapper (f := fl') (fs := fs) wrapper.1 wrapper.2.1 read sp' original caller canonical
  have nonnil : u.regs 0 = btcdAMD64ErrorITabBase :=
    forward.trans (tab.trans (typ.trans table))
  have ptr : u.regs 3 = rs 3 := result.trans (obj.trans value)
  refine ⟨before, u, (call.tail ret).trans ((run.tail last).trans tail), decoded, finalStep,
    pc, rsp.trans (callerTop old), bp', goroutine.trans (g'.trans (tg.trans thread)), segment,
    low.trans (l'.trans (l.trans lo)), high.trans (h'.trans (h.trans hi)), nonnil, ?_⟩
  rw [endMem, ptr, nonnil]
  exact ⟨nz, itab, err, fields, kept, rfl⟩

/-- The final token uses one conversion and returns an operation
count failure with the main operand still present. -/
theorem NopTokenFor.failCount {buf len capacity : Word}
    (req : NopTokenFor buf len capacity live m old fs vm main (r 5) ra (r 14) (r 0) pk 201 t)
    (path : CheckedTrace p start t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk) (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead main 24 (child old) 440)
    (drop : DropImages p live old m) (regions : DropLive live protect old vm main)
    (runtime : Runtime p respond protect start) (canonical : ra.toNat < 2 ^ 47) :
    ∃ before u,
      ViaConversion p protect respond (btcdAMD64ExecuteOpcodeBase + 312) 15 0xacd11f 35
        start before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before u ∧
      OverRejected live m old fs vm (r 5) ra (r 14) false u := by
  obtain ⟨_, v, through, call⟩ := req.over h env images ctx code free clear
  have engine := (returnedFrame h).engine
  have kept : Preserved live old 296 m v.mem := by
    intro a n alive outside
    have gap := separate (free a n alive outside)
    have count := (engine.apart alive).storeField 376 8 (by decide)
    have frame := call.2.2.2.2.2.2.2.2.1
    exact (frame _ _ (fun i hi => le_trans (by decide) (gap i hi))).trans
      ((count.read_store _ _).trans ((nopInspect_framed _ _ _ _
        (fun i hi => le_trans (by decide) (gap i hi))).trans (req.2.1.2.2.2.2 a n alive outside)))
  have image := code.execute.after kept
  have box := drop.convert.after kept
  have table := drop.table.after kept
  have read := region ctx.access.layout.read env.read
  have links := overCounted_links (separate clear) t.mem
  obtain ⟨back, copy, outcome⟩ := call.finish (path.trans through) runtime image.1 image.2.1
    (image.2.2.1.mono regions.original) box.1 box.2.1 table.1
    (table.2.2.1.mono regions.original) read regions.link links.1 links.2
  have after := req.overFields regions free clear item (itemEngine h)
    (fun _ _ alive => engine.apart alive) outcome.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨before, u, tail, decoded, last, result⟩ :=
    outcome.finish after.1 after.2 images read canonical
  exact ⟨before, u, copy.append tail, decoded, last, result⟩

end BtcLean.Impl.ISA.X86.Execute
