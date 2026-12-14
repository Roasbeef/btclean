import BtcLean.Impl.ISA.X86.ExecuteDupCharge
import BtcLean.Impl.ISA.X86.ExecuteSplitSpend

/-!
  # The x86-64 Step read for a one-byte opcode

  Next selects the opcode from the current byte of the active
  script. Opcodes of width one, including OP_DUP, pass three
  zero words for the executeOpcode data argument.

  Checked claims:
  * The selected byte and actual suffix determine the checked
    Next and executeOpcode calls at any represented cursor.
  * The current engine context and live source slot survive the read.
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

/-- OP_DUP has no immediate data bytes. -/
def dupToken : Script.Token := ⟨118, []⟩

/-- The tokenizer consumes exactly one opcode byte and reaches
the opcode call with the specified index and preceding count. -/
theorem PushReady.readOne {byte : UInt8}
    (ready : PushReady live m old fs vm main bp ra g data index bytes pos capacity.toNat
      d ordinal (word count) s)
    (images : Images p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (access : StepAccess p (child old) vm g data bytes)
    (bound : bytes.length ≤ 10000) (op : bytes[pos]'ready.remaining.1 = byte)
    (single : BtcLean.Impl.Btcd.RiscV.OpcodeTable.width byte = 1) :
    Spend.Parses (bytes.drop (pos + 1)) ∧
    ∃ u, ReadOpcode p s (child old) vm data bytes pos capacity.toNat ⟨byte, []⟩
      (bytes.drop (pos + 1)) ordinal (word count) u := by
  obtain ⟨pc, regs, flags, out, tls⟩ := s
  obtain ⟨addr, top, base, receiver, thread, _, lo, hi⟩ := ready.entry
  obtain ⟨idx, scripts, valid, _⟩ := ready.context
  dsimp only at addr top base receiver thread lo hi
  subst pc
  rw [← thread] at access
  obtain ⟨tok, tail, u, read, parsed, run⟩ :=
    readOpcode (fs := tls) (f := flags) access (images.method.after ready.kept).1
      (image.next.after ready.kept).1 top base receiver lo hi
      (by rw [thread, ready.kept _ _ image.guard image.apart]; exact image.room)
      idx scripts valid ready.input ready.remaining.1 (by omega) ctx.fits ctx.limit
      ready.remaining.2 ready.position ready.prior ready.charged
  rw [op, BtcLean.Impl.Btcd.RiscV.OpcodeTable.read_of_width_one _ _ single] at read
  cases Option.some.inj read
  exact ⟨parsed, u, run⟩

/-- The call has a nil immediate slice. The pushed continuation is
already in memory, so storing the same link again leaves it unchanged. -/
theorem ReadOpcode.oneCall {byte : UInt8}
    (read : ReadOpcode p s sp vm data bytes pos cap ⟨byte, []⟩ rest ordinal (word count) u)
    (single : BtcLean.Impl.Btcd.RiscV.OpcodeTable.width byte = 1) :
    OpcodeCall u.mem sp s.fsBase vm (s.regs 14) byte u := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call, _⟩ := read
  obtain ⟨pc, rsp, base, thread, tls, lo, hi, receiver, op, ptr, len, room, link⟩ := call
  simp only [sliceBase, sliceCapacity, single, ↓reduceIte] at ptr room
  refine ⟨pc, rsp, base, thread, tls, lo, hi, receiver, op, ptr, len, room, ?_⟩
  rw [link]
  exact (BtcLean.Impl.Btcd.RiscV.store64_twice ..).symm

/-- The token reader updates only the tokenizer and frame. It
preserves the flags, active script and old stack depth. -/
theorem ReadOpcode.readContext
    (read : ReadOpcode p s sp vm data bytes pos cap token rest ordinal (word count) u)
    (gap : DisjointRead sp 440 vm 440) (context : PushContext s.mem vm index)
    (head : SliceAt s.mem (vm + 288) main (word d) (word 1003)) :
    PushContext u.mem vm index ∧ PushControl vm s.mem u.mem ∧
    SliceAt u.mem (vm + 288) main (word d) (word 1003) ∧
    readLE u.mem (vm + 376) 8 = word count := by
  have field (off : Word) (n : Nat) (ok : off.toNat + n ≤ 440)
      (tok : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
      readLE u.mem (vm + off) n = readLE s.mem (vm + off) n :=
    read.kept (by simpa using gap.field off.toNat n ok) (DisjointRead.atOffsets vm tok)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, charged⟩ := read
  refine ⟨?_, ?_, ?_, charged⟩
  · simp (disch := decide) only [PushContext, field]
    exact context
  · simp (disch := decide) only [PushControl, field, and_self]
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, field] at head ⊢
  exact head

/-- The tokenizer consumes exactly the current OP_DUP and reaches
the opcode call with the specified index and preceding count. -/
theorem PushReady.readDup
    (ready : PushReady live m old fs vm main bp ra g data index bytes pos capacity.toNat
      d ordinal (word count) s)
    (images : Images p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (access : StepAccess p (child old) vm g data bytes)
    (bound : bytes.length ≤ 10000) (op : bytes[pos]'ready.remaining.1 = 118) :
    Spend.Parses (bytes.drop (pos + 1)) ∧
    ∃ u, ReadOpcode p s (child old) vm data bytes pos capacity.toNat dupToken
      (bytes.drop (pos + 1)) ordinal (word count) u :=
  ready.readOne images image ctx access bound op (by decide)

/-- The call has a nil immediate slice. The pushed continuation is
already in memory, so storing the same link again leaves it unchanged. -/
theorem ReadOpcode.dupCall
    (read : ReadOpcode p s sp vm data bytes pos cap dupToken rest ordinal (word count) u) :
    OpcodeCall u.mem sp s.fsBase vm (s.regs 14) 118 u :=
  read.oneCall (by decide)

/-- The token reader updates only the tokenizer and frame. It
preserves the flags, active script and old stack depth. -/
theorem ReadOpcode.dupContext
    (read : ReadOpcode p s sp vm data bytes pos cap dupToken rest ordinal (word count) u)
    (gap : DisjointRead sp 440 vm 440) (context : PushContext s.mem vm index)
    (head : SliceAt s.mem (vm + 288) main (word d) (word 1003)) :
    PushContext u.mem vm index ∧ PushControl vm s.mem u.mem ∧
    SliceAt u.mem (vm + 288) main (word d) (word 1003) ∧
    readLE u.mem (vm + 376) 8 = word count :=
  read.readContext gap context head

end BtcLean.Impl.ISA.X86.Execute
