import BtcLean.Impl.ISA.X86.ExecutePushAgain

/-!
  # The x86-64 engine at a repeated Step call

  Step advances the opcode index once, regardless of the number
  of bytes read for the preceding push. The tokenizer's byte cursor
  already identifies the next opcode and its own ordinal still names
  the previous one.

  Checked claims:
  * The repeated call preserves the tokenizer, saved caller state,
    main stack, dispatch context and protected memory.
  * The ordinal advances independently of the operation count.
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

/-- Step can start another token at the given byte position,
opcode index, operation count and stack depth. The saved slots
are stated after the prologue stores used in the proof of Next. -/
structure PushReady (live : Word → Prop) (m : Memory) (old fs vm main bp ra g data index : Word)
    (bytes : List UInt8) (pos cap d : Nat) (ordinal count : Word) (s : State) : Prop where
  /-- The loop has called Step on the original receiver. -/
  entry : s.pc = btcdAMD64EngineStepBase ∧ s.regs 4 = child old + 376 ∧
    s.regs 5 = child old + 400 ∧ s.regs 0 = vm ∧ s.regs 14 = g ∧ s.fsBase = fs ∧
    s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- The prologue supplies all three caller links. -/
  saved : SavedCalls (stepStores s.mem (child old) vm) (child old) vm bp ra
  /-- Protected memory retains its original values. -/
  kept : Preserved live old 296 m s.mem
  /-- The current script and dispatch flags are unchanged. -/
  context : PushContext s.mem vm index
  /-- The stack has the updated depth in its original allocation. -/
  header : SliceAt s.mem (vm + 288) main (word d) (word 1003)
  /-- The actual remaining bytes have a complete, nonempty parse. -/
  remaining : pos < bytes.length ∧ Spend.Parses (bytes.drop pos)
  /-- The slice, cursor, tables, write barrier and nil error are intact. -/
  input : Input s.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    btcdAMD64Barrier bytes pos cap
  /-- The tokenizer's error data word is still zero. -/
  err : readLE s.mem (vm + 256) 8 = 0
  /-- The engine ordinal names the next token. -/
  position : readLE s.mem (vm + 160) 8 = ordinal
  /-- The tokenizer ordinal still names the preceding token. -/
  prior : (readLE s.mem (vm + 208) 4).truncate 32 = ordinal.truncate 32 - 1
  /-- Data pushes leave the number of charged operations unchanged. -/
  charged : readLE s.mem (vm + 376) 8 = count

/-- The repeated call advances the ordinal by one, preserving the
remaining tokenizer input, call chain and engine context.
The flags, P2SH marker and witness field are preserved as well. -/
theorem AtRepeat.restore
    (entry : AtRepeat t.mem (child old) fs vm g ordinal w)
    (input : Input t.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes pos cap)
    (header : SliceAt t.mem (vm + 288) main (word (d + 1)) (word 1003))
    (current : (readLE t.mem (vm + 208) 4).truncate 32 = ordinal.truncate 32)
    (charged : readLE t.mem (vm + 376) 8 = count)
    (access : StepAccess p (child old) vm g data bytes)
    (space : PushSpace p (child old) vm main data bytes.length d 1003)
    (engine : Allocated p live old vm 440) (free : StackClear live old)
    (saved : SavedCalls t.mem (child old) vm bp ra) (err : readLE t.mem (vm + 256) 8 = 0)
    (kept : Preserved live old 296 m t.mem) (context : PushContext t.mem vm index)
    (more : pos < bytes.length)
    (valid : Spend.Parses (bytes.drop pos)) :
    PushControl vm t.mem w.mem ∧
    PushReady live m old fs vm main bp ra g data index bytes pos
      cap (d + 1) (ordinal + 1) count w := by
  obtain ⟨pc, top, base, receiver, thread, tls, lo, hi, mem⟩ := entry
  have saved' := (repeatSlots access.apart saved ordinal).2.1
  have stack := access.apart.storeField 376 8 (by decide)
  have same (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (away : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 160).toNat) :
      readLE w.mem (vm + off) n = readLE t.mem (vm + off) n := by
    rw [mem, repeatCall]
    have outside : DisjointRead (child old + 376) 8 (vm + off) n := by
      simpa using stack.field off.toNat n fits
    exact (outside.read_store _ _).trans ((DisjointRead.atOffsets vm away).read_store _ _)
  have control : PushControl vm t.mem w.mem := by
    simp (disch := decide) only [PushControl, same, and_true]
  refine ⟨control, ⟨pc, top, base, receiver, thread, tls, lo, hi⟩, mem.symm ▸ saved', ?_, ?_, ?_,
    ⟨more, valid⟩, ?_, (same 256 8 (by decide) (by decide)).trans err, ?_, ?_,
    (same 376 8 (by decide) (by decide)).trans charged⟩
  · intro a n alive gap
    rw [mem, repeatCall]
    exact (((separate (free a n alive gap)).storeField 376 8 (by decide)).read_store _ _).trans
      ((((engine.apart alive).storeField 160 8 (by decide)).read_store _ _).trans
        (kept a n alive gap))
  · simp (disch := decide) only [PushContext, same]
    exact context
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
    simpa only [SliceAt, BitVec.add_assoc] using header
  · rw [mem]
    exact (input.spill ⟨DisjointRead.atOffsets _ (by decide),
      space.engine.field 160 8 (by decide), space.flag.storeField 160 8 (by decide)⟩
      (ordinal + 1)).spill ⟨stack.field 176 88 (by decide),
        access.tables.field 376 8 (by decide), access.stackFlag.storeField 376 8 (by decide)⟩
        (btcdAMD64ExecuteLoopBase + 31)
  · rw [mem, repeatCall]
    exact ((stack.field 160 8 (by decide)).read_store _ _).trans (Scan.read_eight ..)
  rw [same 208 4 (by decide) (by decide), current, BitVec.truncate,
    BitVec.setWidth_add _ _ (by decide)]
  simp

/-- The repeated call advances the ordinal by one, preserving the
remaining tokenizer input, call chain and engine context.
The flags, P2SH marker and witness field are preserved as well. -/
theorem AtRepeat.readyWith
    (entry : AtRepeat t.mem (child old) fs vm g ordinal w)
    (done : PushedSlice p s (child old) vm main data bytes pos cap d 1003 token ordinal count u t)
    (access : StepAccess p (child old) vm g data bytes)
    (space : PushSpace p (child old) vm main data bytes.length d 1003)
    (engine : Allocated p live old vm 440) (free : StackClear live old)
    (saved : SavedCalls t.mem (child old) vm bp ra) (err : readLE t.mem (vm + 256) 8 = 0)
    (kept : Preserved live old 296 m t.mem) (context : PushContext t.mem vm index)
    (more : pos + token.byteSize < bytes.length)
    (valid : Spend.Parses (bytes.drop (pos + token.byteSize))) :
    PushControl vm t.mem w.mem ∧
    PushReady live m old fs vm main bp ra g data index bytes (pos + token.byteSize)
      cap (d + 1) (ordinal + 1) count w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, header, _⟩ := done.back
  exact entry.restore done.next header done.index done.charged access space
    engine free saved err kept context more valid

/-- The repeated call advances the ordinal by one, preserving the
remaining tokenizer input, call chain and engine context. -/
theorem AtRepeat.ready
    (entry : AtRepeat t.mem (child old) fs vm g ordinal w)
    (done : PushedSlice p s (child old) vm main data bytes pos cap d 1003 token ordinal count u t)
    (access : StepAccess p (child old) vm g data bytes)
    (space : PushSpace p (child old) vm main data bytes.length d 1003)
    (engine : Allocated p live old vm 440) (free : StackClear live old)
    (saved : SavedCalls t.mem (child old) vm bp ra) (err : readLE t.mem (vm + 256) 8 = 0)
    (kept : Preserved live old 296 m t.mem) (context : PushContext t.mem vm index)
    (more : pos + token.byteSize < bytes.length)
    (valid : Spend.Parses (bytes.drop (pos + token.byteSize))) :
    PushReady live m old fs vm main bp ra g data index bytes (pos + token.byteSize)
      cap (d + 1) (ordinal + 1) count w := by
  exact (entry.readyWith done access space engine free saved err kept context more valid).2

end BtcLean.Impl.ISA.X86.Execute
