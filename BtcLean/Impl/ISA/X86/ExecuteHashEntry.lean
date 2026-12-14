import BtcLean.Impl.ISA.X86.ExecuteHashCall

/-!
  # The checked x86-64 opcodeHash160 call

  Checked claims:
  * The call pushes the dispatcher continuation and preserves
    each occupied stack header and its source bytes.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}
variable {u w : State} {bytes sig rest : List UInt8} {pos start cap count : Nat}
  {bp ra pair alt script sigCap index ordinal : Word} {token : Script.Token}

/-- The direct call's arguments, link and memory footprint, before
the first instruction of opcodeHash160. The caller's frame and the
engine use distinct addresses, as in the preceding DupN call. -/
structure Hash160Entry (live : Word → Prop) (m : Memory)
    (old fs vm main g : Word) (d : Nat) (t w v : State) : Prop where
  /-- The CALL displacement lands on the linked helper. -/
  pc : v.pc = btcdAMD64OpcodeHash160Base
  /-- The stack pointer addresses the pushed link. -/
  top : v.regs 4 = dupBase (child old) + 128
  /-- The frame pointer still names the dispatcher frame. -/
  bp : v.regs 5 = child old + 32
  /-- The Go thread and TLS base survive. -/
  thread : v.regs 14 = g ∧ v.fsBase = fs
  /-- XMM15 remains zero. -/
  zero : v.regs 46 = 0 ∧ v.regs 47 = 0
  /-- The first argument is the opcode record. -/
  op : v.regs 0 = record btcdAMD64OpcodesBase 169
  /-- The immediate data is a nil byte slice. -/
  empty : v.regs 3 = 0 ∧ v.regs 1 = 0 ∧ v.regs 7 = 0
  /-- The final argument is the engine. -/
  receiver : v.regs 6 = vm
  /-- The dispatcher resumes after the direct call. -/
  link : readLE v.mem (v.regs 4) 8 = btcdAMD64DispatchOpcodeBase + 2437
  /-- The pushed link is the sole memory change since the jump. -/
  memory : v.mem = storeLE 8 w.mem (dupBase (child old) + 128)
    (btcdAMD64DispatchOpcodeBase + 2437)
  /-- No byte of the engine changes during the call setup. -/
  engine : ∀ off n : Nat, off + n ≤ 440 →
    readLE v.mem (vm + word off) n = readLE w.mem (vm + word off) n
  /-- All stack headers agree with their contents before Step. -/
  previous : ∀ off n : Nat, off + n ≤ 24 * d →
    readLE v.mem (main + word off) n = readLE t.mem (main + word off) n
  /-- The script and other protected inputs are still present. -/
  kept : Preserved live old 296 m v.mem

/-- The linked branch for OP_HASH160 reaches the helper with its
arguments in the Go ABI registers and all prior stack slots intact. -/
theorem AtCounted.hash160
    (atJump : AtCounted live m old fs vm main bp ra g data index bytes pos cap d count
      ordinal 169 t u w)
    (code : DispatchImages p live old m) (deep : DupFrame p live old vm main 1003)
    (depth : d ≤ 1000) :
    CheckedArrives p w (Hash160Entry live m old fs vm main g d t w) := by
  obtain ⟨pc, a, flags, out, tls⟩ := w
  obtain ⟨addr, top, base, thread, seg, lo, hi, recv, recPtr, _, ptr, len, room, _⟩ :=
    atJump.handler
  have disp := code.dispatch.after atJump.kept
  dsimp only at addr top base thread seg lo hi recv recPtr ptr len room disp
  change pc = Opcode.target 169 at addr
  rw [hash160Target] at addr
  subst pc tls
  obtain ⟨init, v, trace, start, rsp, bp', tg, fs', l, h, op, x, y, z, obj, mem⟩ :=
    callHash160 (f := flags) (fs := fs) disp.1 disp.2.1 deep.write (top.trans (dupTop _).symm)
  refine ⟨init, v, trace, start, rsp, bp'.trans base, ⟨tg.trans thread, fs'⟩,
    ⟨l.trans lo, h.trans hi⟩, op.trans recPtr, ⟨x.trans ptr, y.trans len, z.trans room⟩,
    obj.trans recv, ?_, mem, ?_, ?_, ?_⟩
  · rw [rsp, mem]
    exact BtcLean.Impl.Btcd.RiscV.readLE_store64 _ _ _
  · intro off n fits
    rw [mem]
    exact ((deep.engine.storeField 128 8 (by decide)).field off n fits).read_store _ _
  · intro off n fits
    rw [mem]
    exact (((deep.array.storeField 128 8 (by decide)).field off n (by omega)).read_store _ _).trans
      (atJump.previous off n fits)
  intro a k alive away
  rw [mem]
  exact (((deep.outside a k alive away).storeField 128 8 (by decide)).read_store _ _).trans
    (atJump.kept a k alive away)

/-- Any occupied item backed by another protected script retains the
same header and payload bytes through the call to opcodeHash160. -/
theorem Hash160Entry.item {v : State} {source sourceCap : Word} {j : Nat}
    (call : Hash160Entry live m old fs vm main g d t w v)
    (item : PushItem p t.mem main source sig.length start sourceCap.toNat j token)
    (src : ParseInput p live m old g source sourceCap sig)
    (before : Preserved live old 296 m t.mem) (bound : j < d) :
    PushItem p v.mem main source sig.length start sourceCap.toNat j token :=
  item.keep src before call.kept fun off n fits => call.previous off n (by omega)

end BtcLean.Impl.ISA.X86.Execute
