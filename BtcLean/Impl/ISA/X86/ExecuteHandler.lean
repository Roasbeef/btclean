import BtcLean.Impl.ISA.X86.ExecuteJump

/-!
  # Selecting the first x86-64 opcode handler

  The same original live set protects the opcode records and absolute
  jump table. The dispatcher uses a new frame but its five stores are
  all inside the parser's old stack range.

  Checked claims:
  * The linked dispatcher reads the actual byte selected by Step.
  * The initial one-byte token up to OP_16 reaches the corresponding
    handler from the public Execute entry.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt ra : Word} {s t : State} {f : Flags} {pk : List UInt8}
  {respond : State → Option State} {op : UInt8}

/-- The two methods, absolute jump table and opcode records required
for the first dispatch are loaded or readable at constructor entry. -/
structure DispatchImages (p : Permissions) (live : Word → Prop) (old : Word) (m : Memory) :
    Prop where
  /-- The method checks the opcode and execution context. -/
  execute : Loaded live old m btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode
    (UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
  /-- The dispatcher reads the record and jumps to the handler. -/
  dispatch : Loaded live old m btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode
    (UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
  /-- The mapped absolute jump table is readable. -/
  targets : Loaded live old m btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets
    (UserSpan p.readable btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets.size)
  /-- The opcode table includes all 256 records. -/
  table : UserSpan p.readable btcdAMD64OpcodesBase (256 * 32)

/-- The first handler starts after the dispatcher's five saves. -/
def handlerMemory (heap : Memory) (sp vm bp ra : Word) (op : UInt8) : Memory :=
  jumpStores (dispatchMemory heap sp vm bp ra op) sp vm

/-- The protected ranges outside the old frame still carry their
original values when control reaches the handler. -/
theorem handlerMemory_kept (free : StackClear live old) (keep : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (bp ra : Word) (op : UInt8) :
    Preserved live old 296 m (handlerMemory heap (child old) vm bp ra op) := by
  intro a n alive outside
  have clear := separate (free a n alive outside)
  exact (jumpStores_framed _ _ _ a n clear).trans
    (dispatchMemory_kept free keep engine bp ra op a n alive outside)

/-- The dispatcher follows the absolute target from the original
mapped table at the index given by the selected live record. -/
theorem DispatchCall.select
    (req : DispatchCall s.mem (child old) fs vm (r 5) ra (r 14) op t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : DispatchImages p live old m) (free : StackClear live old) :
    CheckedArrives p t
      (Handler (dispatchMemory s.mem (child old) vm (r 5) ra op) (child old) fs vm (r 14) op) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, ptr, opcode, nil, len, capacity, mem⟩ := req
  dsimp only at addr top base thread seg lo hi ptr opcode nil len capacity mem
  subst pc out tls
  have data := returnedFrame h
  have keep := dispatchMemory_kept free data.kept data.engine (r 5) ra op
  have image := code.dispatch.after keep
  have safe := separate (free _ _ image.2.2.1 image.2.2.2)
  have write : UserSpan p.writable (child old) 440 := region ctx.access.layout.write env.write
  obtain ⟨initial, u, run, start⟩ :=
    dispatchEntry (f := flags) (fs := fs) image.1 image.2.1 safe write top base
      (by rw [thread]; exact ctx.access.guard)
      (by
        rw [thread, keep _ _ ctx.guard ctx.apart]
        exact enough write ctx.room (by decide))
      ptr opcode nil len capacity lo hi
  rw [thread] at start
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, saved⟩ := start
  have kept : Preserved live old 296 m u.mem := by
    rw [saved]
    exact handlerMemory_kept free data.kept data.engine (r 5) ra op
  obtain ⟨_, v, trace, result⟩ :=
    start.run (code.dispatch.after kept).1 image.2.1 (code.targets.after kept).1
      code.targets.2.1 code.table ((ctx.afterTables kept).2 op).1
  exact ⟨initial, v, run.trans trace, result⟩

/-- With an empty unlocking script and nonempty width-one locking
script starting at or below OP_16, Execute reaches the handler
selected by the first script byte. -/
theorem firstHandler (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (size : r 3 = word pk.length) (pos : 0 < pk.length) (limit : pk.length ≤ 10000)
    (small : pk[0].toNat ≤ 96) (ra : Word) :
    CheckedArrives p (invoke s ra)
      (Handler (dispatchMemory s.mem (child old) vm (r 5) ra pk[0])
        (child old) fs vm (r 14) pk[0]) := by
  obtain ⟨initial, t, run, req⟩ := firstDispatch ret env images ctx code.execute code.table
    stack free apart size pos limit small ra
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, tail, result⟩ := req.select success env ctx code free
  exact ⟨initial, u, run.trans tail, result⟩

end BtcLean.Impl.ISA.X86.Execute
