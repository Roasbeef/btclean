import BtcLean.Impl.ISA.RV64.ExecuteSplitPush
import BtcLean.Impl.ISA.RV64.ExecuteSplitReturn

/-!
  # A checked btcd Execute call on two scripts

  The first DropN conversion separates two script evaluations.
  Their main stack, caller and responder are the same.

  Checked claims:
  * A single nonempty unlocking push reaches a fresh Step on script one.
  * The single locking push decides the actual Execute verdict.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest pk : List UInt8} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

/-- The first conversion protects the script pair and the occupied
slot. The remaining calls are required only after the first
conversion and return to the locking Step. -/
def SplitPushCalls (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old vm pair main ra g : Word) (start : State) : Prop :=
  ∃ during, DropLive live during old vm main ∧ Span during pair 48 ∧
    Runtime p respond during start ∧
    ∀ u, ViaConversion p during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 start u →
      u.pc = btcdRV64EngineStepBase → readLE u.mem (vm + 152) 8 = 1 →
      readLE u.mem (vm + 296) 8 = 1 →
      PushSequenceCalls p live respond m old vm main ra g u 2

/-- The machine path includes the first DropN conversion, the
locking Step with one existing item, the second conversion, and
the final checked return with depth one. -/
def SplitPushReturn (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (old vm ra g : Word) (start : State) (verdict : Bool) : Prop :=
  ∃ during u, ViaConversion p during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 start u ∧
    u.pc = btcdRV64EngineStepBase ∧ readLE u.mem (vm + 152) 8 = 1 ∧
    readLE u.mem (vm + 296) 8 = 1 ∧
    PushSequenceReturn p live respond m old vm ra g u 2 verdict

/-- One complete push on each side of the script boundary runs
from Execute entry through the actual checked caller return. -/
theorem executeSplitPush
    (ret : Returned p live respond old vm pair main alt r m script (word bytes.length) sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) script sigCap bytes)
    (second : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (link : ra &&& ~~~1 = ra) (length : r 11 = word pk.length)
    (unlock : Spend.PushSequence bytes [token]) (lock : Spend.PushSequence pk [next])
    (sigSmall : bytes.length ≤ 10000) (pkSmall : pk.length ≤ 10000)
    (calls : SplitPushCalls p live respond m old vm pair main ra (r 27) (invoke s ra)) :
    SplitPushReturn p live respond m old vm ra (r 27) (invoke s ra)
      (Script.castToBool next.data) := by
  obtain ⟨during, regions, headers, runtime, later⟩ := calls
  obtain ⟨valid, parsed, ⟨lo, hi⟩, _, bound⟩ := unlock.singleRead
  obtain ⟨nonempty, _, _, pos, _⟩ := lock.singleRead
  have nz : word bytes.length ≠ 0 := by
    intro eq
    have eq' := congrArg BitVec.toNat eq
    simp [word] at eq'
    omega
  have nonzero : r 11 ≠ 0 := by
    intro eq
    have eq' := congrArg BitVec.toNat (length.symm.trans eq)
    simp [word] at eq'
    omega
  obtain ⟨_, t, _, req⟩ :=
    firstPush ret env images image first code dispatch table stack free apart frame array
      (ite_eq_right nz) (ite_eq_right nz) (ite_eq_right nz) valid sigSmall parsed lo hi bound ra
  obtain ⟨clear, clearPair⟩ := objectsClear ret apart
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨u, via, ready, item, control, _⟩ :=
    req.switch h env images image first second clear free clearPair away frame array drop
      regions headers runtime clean valid sigSmall parsed length nonzero
  have depth : readLE u.mem (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc, word] using ready.header.2.1
  have replies := later u via ready.pc ready.fields.1 depth
  obtain ⟨v, path, post, both⟩ :=
    ready.splitPush item control h env images image second code dispatch table clear free
      frame array clean pkSmall lock
  exact ⟨during, u, via, ready.pc, ready.fields.1, depth,
    both.returns post path h env images image second clear free frame array drop checks link
      replies pkSmall pos⟩

end BtcLean.Impl.ISA.RV64.Execute
