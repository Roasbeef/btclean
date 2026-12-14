import SailExecuteStart
import BtcLean.Impl.ISA.RV64.ExecutePushOverLimit

/-!
  # RV64 paired Execute states at the first excess stack item

  Relate two consecutive arrivals at Step's depth check. The second
  segment includes the successful check at depth 1,000 and the final
  dispatch. Its endpoint precedes the check at depth 1,001.

  Checked claims:
  * The opcode index advances once. The byte cursor moves by the
    length of the final encoded push.
  * Every earlier item remains intact at the second arrival.
  * Each linked instruction from Execute entry retires in Sail.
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

/-- The paired prefix and the last push expose the consecutive
depth checks and all occupied slots in execution order. -/
def PairedExcess (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (old vm main ra : Word) (bytes : List UInt8) (tokens : List Script.Token)
    (s t : State) : Prop :=
  ∃ prior token pos u, tokens = prior ++ [token] ∧ prior.length = 1000 ∧
    pos = (prior.map Script.Token.byteSize).sum ∧ pos < bytes.length ∧
    Spend.PushSequence (bytes.drop pos) [token] ∧
    Relation.ReflTransGen (PairedIn p ExecuteImages) (invoke s ra) u ∧
    PushAfter live m old vm main ra (r 27) (r 10) 1 bytes pos (r 12).toNat 1000 999 0 u ∧
    PushItems p live m old main (r 10) (r 12).toNat prior u.mem ∧
    Relation.ReflTransGen (PairedIn p ExecuteImages) u t ∧
    PushAfter live m old vm main ra (r 27) (r 10) 1 bytes bytes.length (r 12).toNat
      1001 1000 0 t ∧
    PushItems p live m old main (r 10) (r 12).toNat tokens t.mem

/-- Both segments starting at the returned engine have the same
states in Sail, up to the arrival with the first excess item. -/
theorem ExecuteStart.pairedLimit
    (start : ExecuteStart p live respond old vm pair main alt m r script cap bytes s)
    (ramOK : UserRAM p) (seq : Spend.PushSequence bytes tokens)
    (size : bytes.length ≤ 10000) (depth : tokens.length = 1001) (ra : Word) :
    ∃ t, PairedExcess p live m r old vm main ra bytes tokens s t := by
  obtain ⟨t, prior, token, pos, u, order, count, offset, fits, finalToken, run,
    ready, items, more, done, slots⟩ :=
    Execute.executePushLimit start.ret start.env start.images start.parser start.input
      start.opcode start.dispatch start.table start.stack start.free start.apart
      start.frame start.array rfl start.length rfl size seq depth ra
  have first : u.pc.toNat % 2 = 0 := by rw [ready.pc]; decide
  have last : t.pc.toNat % 2 = 0 := by rw [done.pc]; decide
  exact ⟨t, prior, token, pos, u, order, count, offset, fits, finalToken,
    paired_segment ramOK execute_gap start.text run first, ready, execute_items items,
    paired_segment ramOK execute_gap (Loaded.after (s := invoke s ra) start.text run) more last,
    done, execute_items slots⟩

/-- The constructor with an empty scriptSig supplies the engine for
all 1,001 pushes. Every instruction through the second checkpoint
has a matching Sail retirement. -/
theorem paired_executePushLimit (ramOK : UserRAM p) (seq : Spend.PushSequence bytes tokens)
    (size : bytes.length ≤ 10000) (depth : tokens.length = 1001)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i n 0)
    (entry : Execute.PushOverLimitEntry p live respond m r old ra e bytes) :
    ∃ vm pair main alt s t,
      Returned p live respond old vm pair main alt r m e.script 0 e.cap s ∧
      PairedExcess p live m r old vm main ra bytes tokens s t := by
  obtain ⟨env, clean, pushOnly, minimal, witness, stack, runtime, apart, free, image, first,
    second, length, support, allocations, src, even, images, code, dispatch, table, _, _,
    calls⟩ := entry
  have nonempty : 0 < bytes.length := List.length_pos_of_ne_nil fun h => by
    rw [seq.nil_iff.mp h] at depth
    contradiction
  obtain ⟨vm, pair, main, alt, s, start⟩ := execute_start seq size nonempty e env clean
    pushOnly minimal witness stack runtime apart free image first second length support
    allocations src even images code dispatch table (by
      intro vm pair main alt s ret
      obtain ⟨frame, array, _⟩ := calls vm pair main alt s ret
      exact ⟨frame, array⟩)
  obtain ⟨t, result⟩ := start.pairedLimit ramOK seq size depth ra
  exact ⟨vm, pair, main, alt, s, t, execute_returned start.ret, result⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecuteStart.pairedLimit
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_executePushLimit

end BtcLean.Impl.ISA.RV64.SailCheck
