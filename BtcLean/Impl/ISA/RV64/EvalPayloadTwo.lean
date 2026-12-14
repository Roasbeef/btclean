import BtcLean.Impl.ISA.RV64.EvalPayloadReadFits

/-!
  # Two reads with a single reader allocation on RV64

  The first token is a nonempty push of at most 520 bytes. The next
  payload fits in the reader's existing allocation. A malformed read,
  an ordinary opcode and an empty push all have zero payload length.

  Checked claims:
  * The linked interpreter checks and executes the first token, then
    performs the second read without another allocation.
  * The result distinguishes a malformed token from a successful
    zero-length token and preserves the first stack item.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias fn base sp guard canary data stop ptr buf fresh : Word}
  {r : Nat → Word} {m : Memory} {t : State} {token : Script.Token}
  {op next : UInt8} {tail rest : List UInt8}

/-- Starting at interpreter entry, the second read reaches the linked
dispatch test with the same allocation and the first stack item intact. -/
theorem secondFits
    (prog : Program p m (bias + coreRV64EvalScriptBase) sp guard canary r data stop (op :: tail))
    (env : Inputs p live m (bias + coreRV64EvalScriptBase) sp guard data (op :: tail).length)
    (copy : Eval.Copy.Inputs p live m r (bias + coreRV64EvalScriptBase) sp guard canary)
    (maximum : Span live (bias + coreRV64EvalScriptBase + -0x4b752 + 0x2f9a5a#64)
      coreRV64VectorMax.size)
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (off : r 12 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (runtime : Runtime p live response (bias + coreRV64EvalScriptBase) sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (allocations : Allocations p live response (bias + coreRV64EvalScriptBase) sp
      token.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (lib : Library p live response bias fn sp r m token.data.length)
    (object : Span live (r 11) 32) (low : DisjointRead (sp + -112) 112 (r 11) 32)
    (stack : DisjointRead (r 10) 24 (r 11) 32)
    (away : DisjointRead (r 10) 24 data (op :: tail).length)
    (room : (Output.payload (next :: rest)).length ≤ token.data.length) :
    let base := bias + coreRV64EvalScriptBase
    ∃ buf fresh ptr entry copied loop call,
      Allocated p live response base sp buf token.data.length ⟨base, r, m⟩ entry ∧
      Insertion p live response base fn sp buf fresh ptr token.data.length entry copied ∧
      Heap.Fresh live p.readable p.writable 0 0 buf token.data.length ∧
      StackMove.Allocation (withBuffer live buf token.data.length) p fresh ∧
      Heap.Fresh (StackCopy.withHeader (withBuffer live buf token.data.length) fresh)
        p.readable p.writable 0 0 ptr token.data.length ∧
      CheckedTrace p copied loop ∧
      Following p live base sp guard canary (data + word token.byteSize) stop
        buf fresh ptr r token.data m loop ∧
      ScriptRange loop.mem (data + word token.byteSize) stop (next :: rest) ∧
      EndAt loop.mem (r 11) stop ∧ CheckedTrace p loop call ∧
      ReaderCall base loop.regs loop.mem call ∧
      Returns p call (Again p live base sp guard canary (data + word token.byteSize)
        stop buf fresh ptr r token.data (next :: rest) m) := by
  obtain ⟨buf, fresh, ptr, entry, copied, loop, call, first, calls, reader, alloc, storage,
    trace, state, view, endAt, invoke, args, code⟩ :=
    secondReader prog env copy maximum readable small off parse pos size runtime allocations
      lib object low stack away
  exact ⟨buf, fresh, ptr, entry, copied, loop, call, first, calls, reader, alloc, storage,
    trace, state, view, endAt, invoke, args, state.readFits prog env copy readable parse
      view args code reader alloc storage room⟩

/-- A malformed second token reports false, writes the invalid opcode,
advances past all complete length fields and clears the buffer length. -/
theorem Again.malformed
    (state : Again p live base sp guard canary data stop buf fresh ptr r token.data
      (next :: rest) m t) (bad : Script.Token.read next rest = none) :
    t.regs 10 = 0 ∧ readLE t.mem (sp + 204) 4 = 0xff ∧
    readLE t.mem (sp + 208) 8 = data + word (failedAdvance (next :: rest)) ∧
    Output.Header t.mem (sp + 312) buf buf (buf + word token.data.length) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, outcome, vec, _⟩ := state
  rw [ReadResult, Scan.read, bad] at outcome
  rw [Output.payload, Scan.read, bad] at vec
  exact ⟨outcome.1, outcome.2.1, outcome.2.2, by simpa [word] using vec.1⟩

/-- A successful second read reports true, advances by the second token's
byte size and stores exactly that payload in the original allocation. -/
theorem Again.parsed {second : Script.Token} {suffix : List UInt8}
    (state : Again p live base sp guard canary data stop buf fresh ptr r token.data
      (next :: rest) m t) (ok : Script.Token.read next rest = some (second, suffix)) :
    t.regs 10 = 1 ∧ readLE t.mem (sp + 204) 4 = word second.opcode.toNat ∧
    readLE t.mem (sp + 208) 8 = data + word second.byteSize ∧
    Output.Holds t.mem (sp + 312) buf (buf + word token.data.length) second.data := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, outcome, vec, _⟩ := state
  rw [ReadResult, Scan.read, ok] at outcome
  rw [Output.payload, Scan.read, ok] at vec
  exact ⟨outcome.1, outcome.2.1, outcome.2.2, vec⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
