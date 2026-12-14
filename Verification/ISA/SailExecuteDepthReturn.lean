import SailExecuteDepth

/-!
  # Paired RV64 Execute returns after the first excess push

  The opcode dispatch has returned to Step with 1,001 items.
  The linked depth check skips the normal opcode-index update.
  One runtime response copies the three words supplied at convT.
  Sail retires the linked instructions on both sides of that call.

  Checked claims:
  * The reached conversion carries code 16 and the linked message header.
  * Step, the execution loop and Execute return through their saved
    links. The caller sees a non-nil error and depth 1,001.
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

open Execute (DepthImages DepthLive DepthRejected)

/-- The paired depth checkpoints lead to the actual stack-size
error call and a paired public rejection return, with no Boolean pop. -/
theorem PairedExcess.reject {protect : Word → Prop}
    (path : PairedExcess p live m r old vm main ra bytes tokens s t)
    (ramOK : UserRAM p)
    (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (parser : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) (r 10) (r 12) bytes)
    (support : StackSetup p live old m)
    (op : NewEngine.Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : NewEngine.Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (box : DepthImages p live old m) (regions : DepthLive live protect old vm)
    (runtime : NewEngine.Runtime p respond protect (invoke s ra)) (link : ra &&& ~~~1 = ra) :
    ∃ u, PairedConversion p DepthText protect respond (btcdRV64EngineStepBase + 1284)
      16 0x5a8a0e 38 t u ∧
      PairedReturnIn p DepthText u (DepthRejected live m old vm main ra (r 27) bytes.length
        false) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, run, _, _, last, done, _⟩ := path
  have checked := (execute_trace run).trans (execute_trace last)
  have atLimit : NewEngine.Runtime p respond protect t :=
    fun _ trace => runtime _ (checked.trans trace)
  have clear := (Execute.objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  have base := depthExtends.setup env
  have methods := depthExtends.images images
  have input := depthExtends.input ctx
  have frame := Execute.returnedFrame (depthExtends.success success)
  have error := depth_images box
  obtain ⟨u, via, copy⟩ := done.boxDepth base methods input frame.engine free clear
    error regions (depthExtends.runtime atLimit)
  have loaded := depth_loaded (execute_loaded env support parser images op dispatch done.kept)
    box done.kept
  have safe := depth_safe (execute_safe env support parser images op dispatch regions.outside)
    box regions
  obtain ⟨response, after⟩ := paired_conversion ramOK depth_gap loaded safe via
    (by rw [copy.1]; decide)
  have layout := input.access.layout
  have finish := copy.finish methods error (Execute.region layout.read base.read)
    (Execute.aligned layout.read layout.aligned) link
  exact ⟨u, response, paired_end ramOK depth_gap after finish⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.PairedExcess.reject

end BtcLean.Impl.ISA.RV64.SailCheck
