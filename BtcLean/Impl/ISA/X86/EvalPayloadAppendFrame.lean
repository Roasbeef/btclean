import BtcLean.Impl.ISA.X86.EvalPayloadAppendCall

/-!
  # The live x86-64 frame for another stack insertion

  The call replaces the old reader link. That word is outside the
  interpreter, both stack allocations and the reader's data.

  Checked claims:
  * The copy helper receives the first item intact and the exact second payload.
  * The caller's saved fields, code, guard and cursor survive the call.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)


variable {next : UInt8} {cursor old dest : Word} {cap : Nat}
  {loop invoke : State} {suffix : List UInt8}

/-- The caller supplies the complete old item, exact second payload,
restored helper images, link and updated cursor at the second CALL. -/
def AtAppend (p : Permissions) (live : Word → Prop)
    (base sp low fs err canary ret data stop cursor dest fresh ptr : Word)
    (len cap : Nat) (r : Nat → Word) (bytes : List UInt8) (token : Script.Token)
    (m : Memory) (t : State) : Prop :=
  Inputs p live t.mem r base sp low fs err canary data len ∧
  Mapped base coreAMD64EvalScript t.mem ∧ Mapped (base + 0xd3b0) coreAMD64GetOp t.mem ∧
  LoopFrame p live r m low sp fs err ret stop fresh ptr bytes t.mem ∧
  readLE t.mem (t.regs 4) 8 = base + 1094 + 1017 ∧
  readLE t.mem (sp + 184#64) 8 = cursor + word token.byteSize ∧
  Output.Header t.mem (t.regs 7) fresh (t.regs 6) (t.regs 6) ∧
  DataAllocation (withStack live fresh ptr bytes.length) p dest cap ∧
  Output.Holds t.mem (t.regs 2) dest (dest + word cap) token.data

/-- The helper link preserves the old stack and both its own arguments
after the reader either reuses or replaces the temporary allocation. -/
theorem ReadBack.atAppend
    (state : ReadBack p live base sp low fs err ret cursor stop dest fresh ptr
      cap r bytes (op :: tail) m t)
    (env : Inputs p live t.mem r base sp low fs err canary data k)
    (image : Mapped base coreAMD64EvalScript t.mem)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (getOp : Mapped (base + 0xd3b0) coreAMD64GetOp t.mem)
    (fetch : UserSpan p.executable (base + 0xd3b0) coreAMD64GetOp.size)
    (safe : DisjointRead sp 1848 (fs + 40) 8)
    (reader : DataAllocation live p old bytes.length)
    (alloc : StackMove.Allocation (withBuffer live old bytes.length) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live old bytes.length) fresh)
      p ptr bytes.length)
    (parse : Script.Token.read op tail = some (token, rest)) (fits : token.data.length ≤ cap)
    (path : CheckedTrace p t u)
    (call : AppendCall base sp low fs (r 7) (r 6) (fresh + 24) t.mem u) :
    AtAppend p live base sp low fs err canary ret data stop cursor dest fresh ptr k cap
      r bytes token m u := by
  obtain ⟨_, _, top, _, _, dst, last, src, _, mem⟩ := call
  obtain ⟨_, _, _, frame, read, space, vec⟩ := state
  rw [ReadResult, Scan.read, parse] at read
  rw [Output.payload, Scan.read, parse] at vec
  have key : readLE u.mem (fs + 40) 8 = readLE t.mem (fs + 40) 8 := by
    rw [mem, pushLink_read env.copy.key.2.2.2.1]
  have kept : ReadKeeps (withStack live fresh ptr bytes.length) low sp t.mem u.mem := by
    intro a j _ h _ _ _
    have gap := h.storeField 112 8 (by decide)
    rw [BitVec.add_assoc] at gap
    rw [mem]
    exact gap.read_store _ _
  have current := frame.after env safe reader alloc storage kept
  refine ⟨env.after path key, preserve path image exec, preserve path getOp fetch, current, ?_,
    ?_, ?_, space, ?_⟩
  · rw [mem, top]
    exact Scan.read_eight ..
  · rw [mem, pushLink_read ((above env.copy.depth).field 184 8 (by decide))]
    exact read.2.2
  · rw [last, dst]
    exact current.header
  rw [mem, src]
  exact payloadAfterAt env.copy.depth env.copy.frame
    (freshPrior space fun _ h => .inl (.inl h)) fits vec

end BtcLean.Impl.ISA.X86.Eval.Payload
