import SailExecuteStart

/-!
  # RV64 btcd push sequences through the linked dispatch returns

  Use the engine returned by the four allocation calls. Every step
  from Execute entry through the final return to Step has a matching
  Sail retirement. Execute has not yet checked the last depth or
  popped the result at this boundary.

  Checked claims:
  * Every push up to depth 1,000 leaves its exact slot and payload.
  * The cursor reaches the end of the locking script and the opcode
    index counts tokens, independently of the charged operations.
  * Reading the top item gives the independent evaluator's push truth.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open NewEngine (Setup StackSetup ParserImage ParseInput ObjectRuntime StackRuntime
  ViaObject ObjectCall ViaPair StackCall ViaStack ViaStacks Objects StackAllocations
  Returned Clear StackClear Transaction child child_top)
open Execute (Images DispatchStack invoke PushAfter PushItems PushControl)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair main alt script cap ra data a g len capacity : Word}
  {respond : State → Option State} {s t : State} {code : Array (BitVec 8)}
  {bytes : List UInt8} {tokens : List Script.Token} {n i : Nat}

/-- Execute reaches the stack check with all represented items and
unchanged script controls. Every reached instruction retires in Sail. -/
def PairedPush (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (old vm main ra : Word) (bytes : List UInt8) (tokens : List Script.Token)
    (s t : State) : Prop :=
  Relation.ReflTransGen (PairedIn p ExecuteImages) (invoke s ra) t ∧
  PushAfter live m old vm main ra (r 27) (r 10) 1 bytes bytes.length (r 12).toNat
    tokens.length (tokens.length - 1) 0 t ∧
  PushItems p live m old main (r 10) (r 12).toNat tokens t.mem ∧
  PushControl vm s.mem t.mem

/-- For ordinary user RAM the entire push loop from the returned engine
through the final dispatcher return agrees with Sail on every state. -/
theorem ExecuteStart.paired
    (start : ExecuteStart p live respond old vm pair main alt m r script cap bytes s)
    (ramOK : UserRAM p) (seq : Spend.PushSequence bytes tokens)
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (depth : tokens.length ≤ 1000) (ra : Word) :
    ∃ t, PairedPush p live m r old vm main ra bytes tokens s t := by
  obtain ⟨t, trace, after, items, control⟩ :=
    Execute.executePushSequenceControl start.ret start.env start.images start.parser start.input
      start.opcode start.dispatch start.table start.stack start.free start.apart
      start.frame start.array rfl start.length rfl nonempty size seq depth ra
  have even : t.pc.toNat % 2 = 0 := by rw [after.pc]; decide
  exact ⟨t, paired_segment ramOK execute_gap start.text trace even, after, execute_items items,
    control⟩

/-- With an empty scriptSig and a nonempty locking sequence,
NewEngine returns a usable engine. Sail retires every
Execute instruction through the final Step depth-check entry. -/
theorem paired_executePushSequence (ramOK : UserRAM p) (seq : Spend.PushSequence bytes tokens)
    (size : bytes.length ≤ 10000) (nonempty : 0 < bytes.length)
    (depth : tokens.length ≤ 1000)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i n 0)
    (entry : Execute.PushSequenceEntry p live respond m r old ra e bytes tokens.length) :
    ∃ vm pair main alt s t,
      Returned p live respond old vm pair main alt r m e.script 0 e.cap s ∧
      PairedPush p live m r old vm main ra bytes tokens s t := by
  obtain ⟨env, clean, pushOnly, minimal, witness, stack, runtime, apart, free, image, first,
    second, length, support, allocations, src, even, images, code, dispatch, table, _, _, _,
    calls⟩ := entry
  obtain ⟨vm, pair, main, alt, s, start⟩ := execute_start seq size nonempty e env clean
    pushOnly minimal witness stack runtime apart free image first second length support
    allocations src even images code dispatch table (by
      intro vm pair main alt s ret
      obtain ⟨frame, array, _⟩ := calls vm pair main alt s ret
      exact ⟨frame, array⟩)
  obtain ⟨t, result⟩ := start.paired ramOK seq nonempty size depth ra
  exact ⟨vm, pair, main, alt, s, t, execute_returned start.ret, result⟩

/-- The last occupied slot carries the last independent payload. Its
truth is the legacy top-item verdict before the final Boolean pop. -/
theorem PairedPush.top (path : PairedPush p live m r old vm main ra bytes tokens s t)
    (seq : Spend.PushSequence bytes tokens) (nonempty : 0 < bytes.length) :
    ∃ token, tokens.getLast? = some token ∧ 0 < token.data.length ∧ token.data.length ≤ 520 ∧
      Spend.pushTruth tokens = Script.castToBool token.data ∧
      Execute.PushItem p live m old main (r 10) (tokens.length - 1)
        (bytes.length - token.byteSize) (r 12).toNat token t.mem :=
  path.2.2.1.last seq nonempty

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecuteStart.paired
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_executePushSequence
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.PairedPush.top

end BtcLean.Impl.ISA.RV64.SailCheck
