import SailExecuteLoaded
import SailExecuteCalls

/-!
  # Constructing the engine for paired RV64 push execution

  Both script headers are bound at the transaction entry. For these
  scripts a first nonempty data push rules out the P2SH template.
  The constructor can use the narrowed executable address set without
  changing its returned engine or any reached runtime response.

  Checked claims:
  * The constructor succeeds under the certified fetch restriction.
  * The return also satisfies the caller's original requirements.
  * Every code image remains available at the actual Execute entry.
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

/-- All linked methods and the reached caller frame required by the
push loop. This includes the constructor's checked success under
restricted fetches, with its four explicit runtime responses. -/
structure ExecuteStart (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old vm pair main alt : Word) (m : Memory) (r : Nat → Word) (script cap : Word)
    (bytes : List UInt8) (s : State) : Prop where
  /-- The engine and both stacks are those returned by the constructor. -/
  ret : Returned (executeOnly p) live respond old vm pair main alt r m script 0 cap s
  /-- Every needed image survives to the new call. -/
  text : Loaded p ExecuteImages s.mem
  /-- The constructor frame remains accessible to the interpreter. -/
  env : Setup (executeOnly p) live old m
  /-- The public wrapper, its immediate loop and Step are loaded. -/
  images : Images (executeOnly p) live old m
  /-- Next and the tokenizer tables are loaded. -/
  parser : ParserImage (executeOnly p) live m old (r 27)
  /-- The selected locking script has a complete parse and its recorded capacity. -/
  input : ParseInput (executeOnly p) live m old (r 27) (r 10) (r 12) bytes
  /-- The opcode checker is in the certified family. -/
  opcode : NewEngine.Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
    (TextAccess (executeOnly p) btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
  /-- The actual dispatcher is in the certified family. -/
  dispatch : NewEngine.Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
    (TextAccess (executeOnly p) btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
  /-- The complete opcode table is readable. -/
  table : Span p.readable btcdRV64OpcodesBase (256 * 32)
  /-- The constructor restored the caller stack pointer. -/
  stack : r 2 = old + 200
  /-- The caller's live bytes avoid the reused frame. -/
  free : StackClear live old
  /-- Both engine objects avoid the reused frame. -/
  apart : ∀ vm pair t, ViaPair (executeOnly p) live respond old vm pair r m t →
    Clear old vm 440 ∧ Clear old pair 48
  /-- The dispatcher can use the original backing storage. -/
  frame : DispatchStack (executeOnly p) live old vm main
  /-- No stack spill reaches the header array. -/
  array : DisjointRead (Execute.dispatchBase old) 472 main (24 * 1003)
  /-- The initial locking length is the actual byte count. -/
  length : r 11 = word bytes.length

/-- A represented nonempty push script with an empty scriptSig
reaches the restricted Execute entry with the actual returned engine. -/
theorem execute_start (seq : Spend.PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i n 0)
    (env : Setup p live old m)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (pushOnly : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0)
    (stack : r 2 = old + 200) (runtime : Objects p live respond old r m)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (free : StackClear live old) (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) e.script e.cap [])
    (second : ParseInput p live m old (r 27) (r 10) (r 12) bytes)
    (length : r 11 = word bytes.length)
    (support : StackSetup p live old m) (allocations : StackAllocations p live respond old r m)
    (src : Transaction p live old (r 13)) (even : r 1 &&& ~~~1 = r 1)
    (images : Images p live old m)
    (code : NewEngine.Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : NewEngine.Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (calls : ∀ vm pair main alt s, Returned p live respond old vm pair main alt r m
      e.script 0 e.cap s → DispatchStack p live old vm main ∧
        DisjointRead (Execute.dispatchBase old) 472 main (24 * 1003)) :
    ∃ vm pair main alt s, ExecuteStart p live respond old vm pair main alt m r
      e.script e.cap bytes s := by
  have nonzero : r 11 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (length.symm.trans eq)
    simp [word] at len
    omega
  have room : (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat := by
    have low := first.access.layout.read.1
    have high := env.read.1
    have guard := image.room
    have eq := congrArg BitVec.toNat (child_top old)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child old).toNat + 224) % 2 ^ 64 = old.toNat at eq
    change _ < (old.toNat + 128) % 2 ^ 64
    omega
  have clear : ∀ vm pair t, ViaPair (executeOnly p) live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48 :=
    fun _ _ _ via => apart _ _ _ (execute_pair via)
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    NewEngine.returns_unlessHash (sig := []) (execute_setup env) e (.inr nonzero)
      clean pushOnly (.inr seq.noTemplates.1) stack first.access.guard room
      (execute_objects runtime) clear free (execute_parser image) (execute_input first)
      (execute_input second) length
      (by decide) size (execute_stacks support) (execute_allocations allocations)
      minimal witness src even
  have broad := execute_returned ret
  obtain ⟨frame, array⟩ := calls vm pair main alt s broad
  obtain ⟨_, _, _, _, success⟩ := broad
  have kept := (Execute.returnedFrame success).kept
  exact ⟨vm, pair, main, alt, s, ret, execute_loaded env support image images code dispatch kept,
    execute_setup env, execute_images images, execute_parser image, execute_input second,
    execute_member .opcode code, execute_member .dispatch dispatch, table, stack, free, clear,
    execute_dispatch frame, array, length⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_start

end BtcLean.Impl.ISA.RV64.SailCheck
