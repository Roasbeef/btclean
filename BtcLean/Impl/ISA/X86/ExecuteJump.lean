import BtcLean.Impl.ISA.X86.ExecuteDispatch
import BtcLean.Impl.ISA.X86.Opcode

/-!
  # The x86-64 opcode dispatcher

  The dispatcher saves the Go frame pointer, the engine and three
  payload words. The byte at the selected record indexes the pinned
  absolute address table.

  Checked claims:
  * The stores preserve the linked dispatcher and the caller's links.
  * The jump loads the live record byte and selects the target at
    that index, preserving the remaining arguments.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine (child Clear Setup Parsing StackClear Success)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {old sp fs vm bp ra g : Word} {op : UInt8} {live : Word → Prop}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The dispatch frame saves BP and the receiver, then spills the
data pointer, capacity and length to the argument slots. -/
def jumpStoresWith (m : Memory) (sp vm ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 32) (sp + 112))
    (sp + 48) vm) (sp + 64) ptr) (sp + 80) cap) (sp + 72) len

/-- The dispatch prologue leaves reads outside the stack unchanged. -/
theorem jumpStoresWith_framed (m : Memory) (sp vm ptr len cap : Word) :
    Framed m (jumpStoresWith m sp vm ptr len cap) sp 440 := by
  unfold jumpStoresWith
  iterate 5
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The dispatch frame saves BP and the receiver, then spills the
nil data pointer, capacity and length to the argument slots. -/
def jumpStores (m : Memory) (sp vm : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 32) (sp + 112))
    (sp + 48) vm) (sp + 64) 0) (sp + 80) 0) (sp + 72) 0

/-- The dispatch prologue leaves reads outside the stack unchanged. -/
theorem jumpStores_framed (m : Memory) (sp vm : Word) :
    Framed m (jumpStores m sp vm) sp 440 :=
  jumpStoresWith_framed m sp vm 0 0 0

/-- The original receiver is in RAX and the live record is in RBX
at the first byte load of the switch. -/
def AtJumpWith (heap : Memory) (sp fs vm g ptr len cap : Word) (op : UInt8) (s : State) : Prop :=
  s.pc = btcdAMD64DispatchOpcodeBase + 47 ∧ s.regs 4 = sp + (-64) ∧ s.regs 5 = sp + 32 ∧
  s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.regs 0 = vm ∧ s.regs 3 = record btcdAMD64OpcodesBase op ∧
  s.regs 1 = ptr ∧ s.regs 7 = len ∧ s.regs 6 = cap ∧ s.mem = jumpStoresWith heap sp vm ptr len cap

/-- The nil-slice specialization of the AtJumpWith predicate. -/
def AtJump (heap : Memory) (sp fs vm g : Word) (op : UInt8) (s : State) : Prop :=
  AtJumpWith heap sp fs vm g 0 0 0 op s

/-- The linked dispatcher saves its five words and reaches the
record load with the original engine and opcode pointer. -/
theorem dispatchEntryWith {data size capacity : Word}
    (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (safe : DisjointRead sp 440 btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (write : UserSpan p.writable sp 440)
    (stack : r 4 = sp + 40) (base : r 5 = sp + 112)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 40).toNat)
    (ptr : r 0 = vm) (recPtr : r 3 = record btcdAMD64OpcodesBase op)
    (arg : r 1 = data) (len : r 7 = size) (cap : r 6 = capacity)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase, r, f, m, fs⟩
      (AtJumpWith m sp fs vm (r 14) data size capacity op) := by
  have initial : Framed m m sp 440 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, stack]
  refine ⟨guard, ?_⟩
  rw [ite_eq_right (above room)]
  x86_block mapped
  iterate 4
    simp (config := { failIfUnchanged := false }) only [zeroAdd, stack, base, ptr, arg, cap,
      BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    x86_execute_store mapped safe write
  simp only [zeroAdd, len, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, lo, hi,
    ptr, recPtr, arg, len, cap, rfl⟩
  dsimp only
  decide

/-- The linked dispatcher saves its five words and reaches the
record load with the original engine and opcode pointer. -/
theorem dispatchEntry (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (safe : DisjointRead sp 440 btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (write : UserSpan p.writable sp 440)
    (stack : r 4 = sp + 40) (base : r 5 = sp + 112)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 40).toNat)
    (ptr : r 0 = vm) (recPtr : r 3 = record btcdAMD64OpcodesBase op)
    (nil : r 1 = 0) (len : r 7 = 0) (cap : r 6 = 0)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase, r, f, m, fs⟩ (AtJump m sp fs vm (r 14) op) :=
  dispatchEntryWith mapped ex safe write stack base guard room ptr recPtr nil len cap lo hi

/-- The handler starts at the absolute table entry corresponding to
the original script byte, with that byte zero-extended in RDX. -/
def HandlerWith (heap : Memory) (sp fs vm g ptr len cap : Word) (op : UInt8) (s : State) : Prop :=
  s.pc = Opcode.target op.toNat ∧ s.regs 4 = sp + (-64) ∧ s.regs 5 = sp + 32 ∧
  s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.regs 0 = vm ∧ s.regs 3 = record btcdAMD64OpcodesBase op ∧
  s.regs 2 = op.toBitVec.zeroExtend 64 ∧
  s.regs 1 = ptr ∧ s.regs 7 = len ∧ s.regs 6 = cap ∧
  s.mem = jumpStoresWith heap sp vm ptr len cap

/-- The nil-slice specialization of the HandlerWith predicate. -/
def Handler (heap : Memory) (sp fs vm g : Word) (op : UInt8) (s : State) : Prop :=
  HandlerWith heap sp fs vm g 0 0 0 op s

/-- A linked record byte and mapped absolute target table determine
the checked branch to the selected handler. -/
theorem AtJumpWith.run {s : State} {data size capacity : Word}
    (h : AtJumpWith heap sp fs vm g data size capacity op s)
    (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode s.mem)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (targets : Mapped btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets s.mem)
    (read : UserSpan p.readable btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets.size)
    (table : UserSpan p.readable btcdAMD64OpcodesBase (256 * 32))
    (byte : s.mem (record btcdAMD64OpcodesBase op) = op.toBitVec) :
    CheckedArrives p s (HandlerWith heap sp fs vm g data size capacity op) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := s
  obtain ⟨addr, top, base, thread, seg, lo, hi, ptr, recPtr, arg, len, cap, memory⟩ := h
  dsimp only at addr top base thread seg lo hi ptr recPtr arg len cap memory mapped targets byte
  subst pc tls
  have tableSize : btcdAMD64OpcodeTargets.size = 2048 := by decide
  rw [tableSize] at read
  have bound := op.toNat_lt
  have load : out (rs 3) = op.toBitVec := by rw [recPtr, byte]
  obtain ⟨initial, t, trace, dest, mem, _, segment, value, _, same⟩ :=
    Opcode.jump (r := rs) (f := flags) (fs := fs) mapped ex targets
      (by rw [recPtr]; exact recordAccess table op)
      (by
        rw [load]
        exact read.field (8 * op.toNat) 8 (by omega))
  rw [load] at dest value
  refine ⟨initial, t, trace, dest, ?_, ?_, ?_, segment, ?_, ?_, ?_, ?_, value,
    ?_, ?_, ?_, mem.trans memory⟩
  all_goals rw [same _ (by decide) (by decide)]
  all_goals assumption

/-- A linked record byte and mapped absolute target table determine
the checked branch to the selected handler. -/
theorem AtJump.run {s : State} (h : AtJump heap sp fs vm g op s)
    (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode s.mem)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (targets : Mapped btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets s.mem)
    (read : UserSpan p.readable btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets.size)
    (table : UserSpan p.readable btcdAMD64OpcodesBase (256 * 32))
    (byte : s.mem (record btcdAMD64OpcodesBase op) = op.toBitVec) :
    CheckedArrives p s (Handler heap sp fs vm g op) :=
  AtJumpWith.run h mapped ex targets read table byte

/-- The stack saves in dispatchOpcode preserve the return addresses
of Step and executeOpcode as well as the saved receiver. -/
theorem jumpStores_links (m : Memory) (sp vm bp ra : Word) (op : UInt8) :
    let out := jumpStores (dispatchMemory m sp vm bp ra op) sp vm
    readLE out (sp + 32) 8 = sp + 112 ∧
    readLE out (sp + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
    readLE out (sp + 48) 8 = vm ∧ readLE out (sp + 112) 8 = sp + 368 ∧
    readLE out (sp + 120) 8 = btcdAMD64EngineStepBase + 331 := by
  simp (disch := decide) only [jumpStores, dispatchMemory, checkMemory, opcodeStores,
    opcodeMemory, DisjointRead.read_field, Scan.read_eight]
  trivial

end BtcLean.Impl.ISA.X86.Execute
