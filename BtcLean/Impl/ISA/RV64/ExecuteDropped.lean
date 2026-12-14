import BtcLean.Impl.ISA.RV64.ExecuteDropRuntime

/-!
  # Returning to Step after the RV64 alternate stack drop

  The 56-byte DropN frame fits inside the former parser frame.
  All checks up to convT follow the loaded client code. After the
  conversion only the local frame and bytes outside the protected
  set can have changed.

  Checked claims:
  * The original parser bound and slots suffice for DropN,
    independently of the updated opcode index.
  * The first zero reaches Step after boxing exactly one error
    through the mapped conversion helper.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (errorType Keeps)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {pk : List UInt8}

/-- DropN occupies the 56 bytes immediately below Step. -/
def dropBase (old : Word) : Word := child old + 72

/-- The DropN epilogue restores the Step stack pointer. -/
theorem drop_top (old : Word) : dropBase old + 56 = base old := by
  unfold dropBase base
  rw [BitVec.add_assoc]
  rfl

/-- The opcode index write at the end of Step's first opcode. -/
def beforeDrop (heap : Memory) (old vm main ra : Word) : Memory :=
  storeLE 8 (afterZero heap old vm main ra) (vm + 160) 1

/-- Incrementing the opcode index retains the live inputs. -/
theorem beforeDrop_kept (h : Success p live old vm pair m r script 0 cap main alt s)
    (free : StackClear live old) (frame : DispatchStack p live old vm main) (ra : Word) :
    Preserved live old 296 m (beforeDrop s.mem old vm main ra) :=
  (returnedFrame h).engine.preserved (afterZero_kept h free frame ra)
    (Framed.write (by decide) (fun _ _ _ => rfl))

/-- The linked drop call reaches the mapped conversion helper, then
returns to Step with the error object and all protected reads outside
its local frame preserved. -/
theorem DropAt.run {next : Word}
    (req : DropAt heap (base old) vm (r 27) next t)
    (path : CheckedTrace p start t) (kept : Preserved live old 296 m
      (storeLE 8 heap (vm + 160) next))
    (env : Setup p live old m) (images : DropImages p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) (free : StackClear live old)
    (liveCode : ∀ x, live x → protect x) (link : Span protect (dropBase old) 8)
    (runtime : Runtime p respond protect start) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 start u ∧
      Dropped protect (storeLE 8 heap (vm + 160) next) (dropBase old) (r 27) u := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, dest, top, thread, _, count, mem⟩ := req
  dsimp only at addr dest top thread count mem
  subst pc out
  have layout := ctx.access.layout
  have method := images.method.after kept
  have jump := images.jump.after kept
  have box := images.convert.after kept
  have table := images.table.after kept
  have safe (a : Word) (n : Nat) (alive : Span live a n) (outside : DisjointRead old 296 a n) :
      DisjointRead (dropBase old) 56 a n :=
    (free a n alive outside).2.1.storeField 72 56 (by decide)
  have aligned : (dropBase old).toNat % 8 = 0 :=
    (Spend.rvSlot (n := 8) layout.write layout.aligned (by decide) (by decide) (by decide)).1
  have bound := (enough layout.write env.write ctx.room).2.2
  obtain ⟨call, trace, request⟩ :=
    requestDrop (r := rs) method.1 method.2.1 (safe _ _ method.2.2.1 method.2.2.2)
      jump.1 jump.2.1 (safe _ _ jump.2.2.1 jump.2.2.2) (layout.write.field 72 56 (by decide))
      aligned (top.trans (drop_top old).symm) (by rw [thread]; exact ctx.access.guard)
      (by rw [thread, kept _ _ ctx.guard ctx.apart, drop_top]; exact bound) count
  rw [dest, thread] at request
  have frame := request.2.2.2.2.2.2.1
  exact request.finish (path.trans trace) runtime (trace.mapped method.1 method.2.1.2)
    method.2.1 (method.2.2.1.mono liveCode) (trace.mapped box.1 box.2.1.2) box.2.1
    (frame.mapped (safe _ _ table.2.2.1 table.2.2.2) table.1) (table.2.2.1.mono liveCode)
    (layout.read.field 72 56 (by decide)) aligned link

/-- For a first opcode the linked drop call returns to Step with the
conversion result and all protected reads outside its frame preserved. -/
theorem DropCall.run
    (req : DropCall heap (base old) vm (r 27) t)
    (path : CheckedTrace p start t) (kept : Preserved live old 296 m
      (storeLE 8 heap (vm + 160) 1))
    (env : Setup p live old m) (images : DropImages p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) (free : StackClear live old)
    (liveCode : ∀ x, live x → protect x) (link : Span protect (dropBase old) 8)
    (runtime : Runtime p respond protect start) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 start u ∧
      Dropped protect (storeLE 8 heap (vm + 160) 1) (dropBase old) (r 27) u := by
  exact DropAt.run (next := 1) req path kept env images ctx free liveCode link runtime

/-- For the one-byte OP_0 case, Execute reaches Step after a single
external call copying the DropN error. The error is present at the
continuation, before Step ignores it. -/
theorem zeroDropped (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [0])
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : DispatchStack p live old vm main)
    (drop : DropImages p live old m)
    (liveCode : ∀ x, live x → protect x) (link : Span protect (dropBase old) 8)
    (size : r 11 = 1) (ra : Word) (runtime : Runtime p respond protect (invoke s ra)) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 (invoke s ra) u ∧
      Dropped protect (beforeDrop s.mem old vm main ra) (dropBase old) (r 27) u := by
  obtain ⟨t, run, req⟩ := dropAfterZero ret env images ctx code dispatch table stack free
    apart frame size ra
  obtain ⟨_, _, _, _, success⟩ := ret
  exact req.run run (beforeDrop_kept success free frame ra) env drop ctx free liveCode link runtime

end BtcLean.Impl.ISA.RV64.Execute
